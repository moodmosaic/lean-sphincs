import Support
import Hedgehog

/-!
# Keys, signatures and call data

What the EVM driver verifies: a key and a message, a signature that the oracle
made and a change to it, and the call data that carries them to the verifier:
in the encoding of `abi.encodeCall`, or in another, which it refuses.
-/

open Hedgehog Support

namespace EvmProperty

open leanSphincs leanSphincs.Spec

/-! ### Keys and signatures, made by the oracle -/

/-- A key of the oracle (`oracle/signer.py`): its seed is 32 bytes of one value, so that few keys are made. -/
structure Key where
  seed : UInt8
  b : Nat
  /-- The kept leaves start at `offset * 2^b`; without one, the key is that of `sphincs.keygen`. -/
  offset : Option Nat
  deriving Repr, Inhabited

def Key.name (key : Key) : String :=
  let offset := match key.offset with
    | some offset => toString offset
    | none => "-"
  s!"{hex (List.replicate 32 key.seed)}:{key.b}:{offset}"

def genKey : Gen Key :=
  Gen.frequency [
    (1, do
      let seed ← Gen.integral (.constant 0 3)
      let b ← Gen.nat (.constant 4 7)
      pure ⟨seed, b, none⟩),
    (3, do
      let seed ← Gen.integral (.constant 0 3)
      let b ← Gen.nat (.constant 2 5)
      let offset ← genNatBits (LAYERS.getD 2 0 - b)
      pure ⟨seed, b, some offset⟩)]

/-- A message: one of a few, so that the oracle signs it once, or any `MSG_LEN` bytes. -/
def genMessage : Gen (List UInt8) :=
  Gen.frequency [
    (3, (fun (i : UInt8) => (List.range MSG_LEN).map fun j => i + 7 * j.toUInt8) <$> Gen.integral (.constant 0 7)),
    (1, genBytesN MSG_LEN)]

/-- What is done to a signature of the key before it is verified. -/
inductive Change where
  | none
  /-- A layer signed again at another counter whose digits sum to the target: still a signature. -/
  | counter (layer skip : Nat)
  /-- A layer signed again at a digit sum next to the target. -/
  | sum (layer total : Nat)
  /-- The counter of a layer replaced by another whose digits sum to the target, the chain values kept. -/
  | counterOnly (layer skip : Nat)
  /-- Signed as the key whose root differs in one bit. -/
  | rootBit (bit : Nat)
  | flip (position bit : Nat)
  /-- Two parts of the same size exchanged. -/
  | swap (first second size : Nat)
  | flipMessage (position bit : Nat)
  | flipKey (position bit : Nat)
  | cut (count : Nat)
  | extend (bytes : List UInt8)
  deriving Repr

/-- A byte of a signature, its field drawn first: a counter is as common as a chain value. -/
def genPosition : Gen Nat := do
  let within ← Gen.nat (.constant 0 (N - 1))
  let layer ← Gen.nat (.constant 0 2)
  Gen.choice [
    pure within,
    (fun c => N + (A + 1) * N * c + within) <$> Gen.nat (.constant 0 (K - 1)),
    (fun c z => N + (A + 1) * N * c + N * (z + 1) + within) <$> Gen.nat (.constant 0 (K - 1))
      <*> Gen.nat (.constant 0 (A - 1)),
    (fun k => layerStart layer + k) <$> Gen.nat (.constant 0 3),
    (fun i => layerStart layer + 4 + N * i + within) <$> Gen.nat (.constant 0 (V - 1)),
    (fun z => layerStart layer + wotsBytes + N * z + within) <$>
      Gen.nat (.constant 0 (LAYERS.getD layer 0 - 1))]

/-- Two parts of one kind: FORS openings, chain values of a layer, siblings of a layer, or the two lower layers. -/
def genSwap : Gen Change := do
  let layer ← Gen.nat (.constant 0 2)
  Gen.choice [
    (fun a b => .swap (N + (A + 1) * N * a) (N + (A + 1) * N * b) ((A + 1) * N)) <$>
      Gen.nat (.constant 0 (K - 1)) <*> Gen.nat (.constant 0 (K - 1)),
    (fun a b => .swap (layerStart layer + 4 + N * a) (layerStart layer + 4 + N * b) N) <$>
      Gen.nat (.constant 0 (V - 1)) <*> Gen.nat (.constant 0 (V - 1)),
    (fun a b => .swap (layerStart layer + wotsBytes + N * a) (layerStart layer + wotsBytes + N * b) N) <$>
      Gen.nat (.constant 0 (LAYERS.getD layer 0 - 1)) <*> Gen.nat (.constant 0 (LAYERS.getD layer 0 - 1)),
    pure (.swap (layerStart 0) (layerStart 1) (wotsBytes + LAYERS.getD 0 0 * N))]

def genChange : Gen Change := do
  let layer ← Gen.nat (.constant 0 2)
  let bit ← Gen.nat (.constant 0 7)
  Gen.frequency [
    (5, pure .none),
    (2, .counter layer <$> Gen.nat (.constant 0 1)),
    (4, .sum layer <$> Gen.element [T - 1, T + 1]),
    (2, .counterOnly layer <$> Gen.nat (.constant 0 1)),
    (1, .rootBit <$> Gen.nat (.constant 0 (8 * N - 1))),
    (6, (.flip · bit) <$> genPosition),
    (2, genSwap),
    (1, (.flipMessage · bit) <$> Gen.nat (.constant 0 (MSG_LEN - 1))),
    (1, (.flipKey · bit) <$> Gen.nat (.constant 0 (2 * N - 1))),
    (1, .cut <$> Gen.nat (.linear 1 40)),
    (1, .extend <$> genBytes (.linear 1 40))]

/-- A change that leaves a signature of the key. -/
def genKept : Gen Change := do
  let layer ← Gen.nat (.constant 0 2)
  Gen.frequency [(3, pure .none), (1, .counter layer <$> Gen.nat (.constant 0 1))]

def flipBit (bytes : List UInt8) (position bit : Nat) : List UInt8 :=
  bytes.modify position (· ^^^ (1 <<< bit.toUInt8))

def swapParts (bytes : List UInt8) (first second size : Nat) : List UInt8 :=
  let (low, high) := (min first second, max first second)
  if low = high then bytes
  else
    bytes.take low ++ (bytes.drop high).take size ++ (bytes.drop (low + size)).take (high - low - size) ++
      (bytes.drop low).take size ++ bytes.drop (high + size)

/-- A public key, a message and a signature to verify. -/
structure Triple where
  pk : List UInt8
  m : List UInt8
  sig : List UInt8

def askTriple (oracle : Oracle) (words : List String) : TestT IO (List UInt8 × List UInt8) := do
  let answer ← oracle.ask words
  match (answer.splitOn "\t").map unhex? with
  | [some first, some second] => pure (first, second)
  | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The triple of a change, and whether it is a signature of the key on the message. -/
def materialize (oracle : Oracle) (key : Key) (m : List UInt8) (change : Change) : TestT IO (Triple × Bool) := do
  let (pk, sig) ← askTriple oracle ["sign", key.name, hex m]
  let resign (layer total skip : Nat) (counterOnly : Bool) : TestT IO (List UInt8) :=
    oracle.askBytes ["resign", key.name, hex m, hex sig, toString layer, toString total, toString skip,
      if counterOnly then "1" else "0"]
  match change with
  | .none => pure (⟨pk, m, sig⟩, true)
  | .counter layer skip => do pure (⟨pk, m, ← resign layer T skip false⟩, true)
  | .sum layer total => do pure (⟨pk, m, ← resign layer total 0 false⟩, false)
  | .counterOnly layer skip => do pure (⟨pk, m, ← resign layer T skip true⟩, false)
  | .rootBit bit => do
    let (pk, sig) ← askTriple oracle ["rootbit", key.name, hex m, toString bit]
    pure (⟨pk, m, sig⟩, false)
  | .flip position bit => pure (⟨pk, m, flipBit sig position bit⟩, false)
  | .swap first second size =>
    let swapped := swapParts sig first second size
    pure (⟨pk, m, swapped⟩, swapped == sig)
  | .flipMessage position bit => pure (⟨pk, flipBit m position bit, sig⟩, false)
  | .flipKey position bit => pure (⟨flipBit pk position bit, m, sig⟩, false)
  | .cut count => pure (⟨pk, m, sig.take (sig.length - count)⟩, false)
  | .extend bytes => pure (⟨pk, m, sig ++ bytes⟩, false)

/-! ### Call data -/

/-- A 32-byte word of a number. -/
def word (n : Nat) : List UInt8 := be 32 n

/-- The zero bytes after an argument of `length` bytes, to a whole word. -/
def paddingOf (length : Nat) : Nat := (32 - length % 32) % 32

/-- An argument as the ABI writes it: its length, its bytes, and zero bytes
to a whole word. -/
def tailOf (bytes : List UInt8) : List UInt8 :=
  word bytes.length ++ bytes ++ List.replicate (paddingOf bytes.length) 0

/-- Where the bytes of the key start in the canonical encoding: after the
selector, the three offsets and the length of the key. -/
def keyAt : Nat := 4 + 3 * 32 + 32

/-- Where the bytes of the message start there. -/
def messageAt : Nat := keyAt + 2 * N + paddingOf (2 * N) + 32

/-- Where the bytes of the signature start there. -/
def signatureAt : Nat := messageAt + MSG_LEN + paddingOf MSG_LEN + 32

/-- The call data of the canonical encoding: selector, three offsets, three
arguments. -/
def callDataLength : Nat := signatureAt + SIG + paddingOf SIG

/-- The length of the ABI body: call data without the four bytes of the
selector. -/
def bodyLength : Nat := callDataLength - 4

/-- The orders of the three arguments, the canonical one first. -/
def orders : List (List Nat) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-- The length of an argument of the scheme: the key (field 0), the message
(1), the signature (2). -/
def lengthOf (field : Nat) : Nat := [2 * N, MSG_LEN, SIG].getD field 0

/-- How the arguments are written as call data.  The verifier takes the
first alone, and reverts on any other. -/
inductive Encoding where
  /-- The encoding of `abi.encodeCall`. -/
  | canonical
  /-- A byte of the padding after an argument is not zero. -/
  | dirty (field position : Nat) (value : UInt8)
  /-- The arguments in another order after the head, or behind bytes, each
  offset pointing at its own.  The ABI decodes it to the same arguments, and
  in another order the call data has the canonical length. -/
  | moved (order : List Nat) (junk : List UInt8)
  /-- Bytes after the padded signature. -/
  | trailing (junk : List UInt8)
  /-- Only some of the bytes of padding after the signature. -/
  | unpadded (kept : Nat)
  /-- Another length word of an argument, the bytes as they are. -/
  | declared (field length : Nat)
  /-- Another offset word of an argument, the bytes as they are. -/
  | offset (field value : Nat)
  /-- The call data cut short, or with zero bytes after it. -/
  | truncated (length : Nat)
  | selector (bytes : List UInt8)
  deriving Repr

/-- An encoding other than the canonical one. -/
def genOdd : Gen Encoding := do
  let value ← Gen.integral (.constant 1 255)
  let field ← Gen.nat (.constant 0 2)
  let length := lengthOf field
  Gen.frequency [
    (3, (.dirty field · value) <$>
      Gen.nat (.constant 0 (paddingOf length - 1))),
    (1, .moved [0, 1, 2] <$> genBytes (.linear 1 80)),
    (1, (.moved · []) <$> Gen.element (orders.drop 1)),
    (1, .trailing <$> genBytes (.linear 1 80)),
    (1, .unpadded <$> Gen.nat (.constant 0 (paddingOf SIG - 1))),
    (1, .declared field <$> Gen.choice [
      Gen.nat (.constant (length - 40) (length + 54)), genNatBits 256,
      pure length,
      Gen.element [0, 1, length - 1, length + 1, length + paddingOf length,
        length + 32, 2 ^ 64 - 1, 2 ^ 64]]),
    (1, .offset field <$> Gen.choice [
      Gen.nat (.constant 0 400), genNatBits 256, genNatBits 64,
      Gen.element [0, 1, 95, 96, 97, 191, 192, 193, 287, 288, 289, 288 + 256,
        bodyLength - 32, bodyLength - 31, bodyLength - 1, bodyLength,
        2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 96, 2 ^ 255]]),
    (1, .truncated <$> Gen.choice [
      Gen.nat (.constant 0 400),
      Gen.nat (.constant (callDataLength - 60) (callDataLength + 10)),
      Gen.element [0, 1, 3, 4, 35, 36, 67, 68, 99, 100, 131, 132, 227, 228,
        323, 324, callDataLength - 32, callDataLength - 13,
        callDataLength - 12, callDataLength - 1, callDataLength,
        callDataLength + 1, callDataLength + 32]]),
    (1, .selector <$> genBytes (.constant 0 4))]

def genEncoding : Gen Encoding := Gen.frequency [(2, pure .canonical), (3, genOdd)]

/-- A change and an encoding.  Most often one of the two is plain: a change
shows on call data that the verifier takes, and an encoding shows on a
signature that would be accepted. -/
def genCase : Gen (Change × Encoding) :=
  Gen.frequency [
    (3, (·, Encoding.canonical) <$> genChange),
    (5, Prod.mk <$> genKept <*> genOdd),
    (2, Prod.mk <$> genChange <*> genEncoding)]

/-- The call data of `verify(bytes pk, bytes message, bytes sig)`. -/
def encode (selector : List UInt8) (t : Triple) : Encoding → List UInt8
  | .canonical => plain
  | .dirty field position value =>
    let first := startOf field + 32 + (parts.getD field []).length
    plain.modify (first + position) (fun _ => value)
  | .moved order junk => laid order junk
  | .trailing junk => plain ++ junk
  | .unpadded kept =>
    plain.take (plain.length - paddingOf t.sig.length + kept)
  | .declared field length => setWord plain (startOf field) length
  | .offset field value => setWord plain (4 + 32 * field) value
  | .truncated length => (plain ++ List.replicate 32 0).take length
  | .selector bytes => bytes ++ plain.drop 4
where
  parts : List (List UInt8) := [t.pk, t.m, t.sig]
  /-- The bytes that the arguments before `i` in `order` take. -/
  before (order : List Nat) (i : Nat) : Nat :=
    ((order.takeWhile (· != i)).map fun j =>
      (tailOf (parts.getD j [])).length).sum
  /-- The arguments in `order` after the head and `junk`. -/
  laid (order : List Nat) (junk : List UInt8) : List UInt8 :=
    let offsets := (List.range 3).map fun i =>
      word (3 * 32 + junk.length + before order i)
    selector ++ offsets.flatten ++ junk ++
      (order.map fun i => tailOf (parts.getD i [])).flatten
  plain : List UInt8 := laid [0, 1, 2] []
  /-- Where the length word of an argument is in `plain`. -/
  startOf (field : Nat) : Nat := 4 + 3 * 32 + before [0, 1, 2] field
  setWord (bytes : List UInt8) (position n : Nat) : List UInt8 :=
    bytes.take position ++ word n ++ bytes.drop (position + 32)

/-- The arguments that the verifier takes from call data, or none when it
reverts.

It takes the encoding of `abi.encodeCall` on a key, a message and a signature
of the scheme's lengths, and nothing else: the exact length, the three
offsets, the three lengths, and every byte of padding zero. -/
def decode (selector calldata : List UInt8) : Option Triple :=
  let held : Triple := ⟨(calldata.drop keyAt).take (2 * N),
    (calldata.drop messageAt).take MSG_LEN,
    (calldata.drop signatureAt).take SIG⟩
  if held.pk.length = 2 * N ∧ held.m.length = MSG_LEN ∧
      held.sig.length = SIG ∧
      calldata = encode selector held .canonical then some held
  else none

/-! ### A call of the verifier -/

/-- The hashes of a verification that stops at the digit sum of a layer, and of one that reaches the root. -/
def hashesToLayer : Nat → Nat
  | 0 => 1 + K * (A + 1) + 1 + 1
  | layer + 1 => hashesToLayer layer + (V * (W - 1) - T) + 1 + LAYERS.getD layer 0 + 1

def hashesToRoot : Nat := hashesToLayer 2 + (V * (W - 1) - T) + 1 + LAYERS.getD 2 0

structure Result where
  status : String
  output : List UInt8
  gas : Nat
  /-- The inputs of the KECCAK256 instructions, in order. -/
  inputs : List (List UInt8)

def parseInputs (text : String) : Option (List (List UInt8)) :=
  if text = "-" then some [] else (text.splitOn ",").mapM unhex?

def callVerifier (oracle : Oracle) (calldata : List UInt8) : TestT IO Result := do
  let answer ← oracle.ask ["call", hex calldata]
  match answer.splitOn "\t" with
  | [status, output, gas, inputs] =>
    match unhex? output, gas.toNat?, parseInputs inputs with
    | some output, some gas, some inputs => pure ⟨status, output, gas, inputs⟩
    | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
  | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The status of a call and what it returned: `true` and `false` for the
two words of a boolean. -/
def showAnswer (result : Result) : String :=
  if result.output.isEmpty then result.status
  else if result.output == word 1 then s!"{result.status} true"
  else if result.output == word 0 then s!"{result.status} false"
  else s!"{result.status} {hex result.output}"

/-- The Keccak-256 inputs of a run of the specification, in order. -/
def hashInputs (calls : Calls) : TestT IO (List (List UInt8)) :=
  match (paddedInputs calls).mapM unpadKeccak with
  | some inputs => pure inputs
  | none => failWith "a call of the permutation is not part of a Keccak-256 hash"

/-- What Foundry's measure adds to the gas of the verifier's frame: the static
call from its test contract. -/
def callOverhead : Nat := 145

end EvmProperty
