import Property.Evm.Game
import Property.Evm.Gas

/-!
# The EVM verifier against the specification

`evm/asm/main.eas` is the verifier, written in Geas and assembled to
`evm/bytecode/leansphincs.hex`; its tests are vectors that `evm/sphincs.py`
made.

Here that bytecode runs in the Python execution specs (`oracle/evm.py`), and
its answer is held to `Spec.verify`, run over Keccak-f[1600], on generated
calls:

* signatures of keys that reach every top leaf, at the least counter and at
  others;
* signatures changed in one field, signed at a digit sum next to the target,
  or made for another root;
* call data in the encoding of `abi.encodeCall`, the only one the verifier
  takes, and in others, on which it must revert: the ABI decodes some of them
  to the same arguments;
* calls that no signer and no encoder makes: bytes of padding set in more
  than one place, or one bit of them alone, each bit of the selector and of
  the head flipped alone, the same bits flipped in two words of the head, a
  counter of `2^16` or more, the arguments in another order, a call with
  value, and a code in the place of a hash.

The inputs of every KECCAK256 that the verifier runs are compared with the
Keccak-256 inputs of `Spec.verify`, so a byte that the verifier hashes and
the specification does not is seen even when both refuse.

The gas that the execution specs charge is held to what the repository
records: on every call to the bound under which the Foundry test holds a
vector it accepts, and on those vectors to the range that `README.md` gives
as measured.

`Property/Evm/Gas.lean` holds the gas of a frame to a model of its stages,
and a call to the gas that its frame uses.

`Property/Evm/Game.lean` keeps what the keys have signed, and holds the three verifiers to it after each command.

```
lake exe evm-property             # 100 cases of each.
lake exe evm-property 2000
MADHOUSE=1 lake exe evm-property  # The scenario of `Property/Evm/Game.lean` in random sequences.
```
-/

open Hedgehog Support

namespace EvmProperty

open leanSphincs leanSphincs.Spec

/-- Name where a verification of the specification stopped, from the number of its hashes. -/
def classifyStop (accepted : Bool) (hashes : Nat) : TestT IO Unit := do
  cover 15 "accepted" accepted
  cover 4 "refused at the digit sum of layer 0" (hashes = hashesToLayer 0)
  cover 2 "refused at the digit sum of layer 1" (hashes = hashesToLayer 1)
  cover 2 "refused at the digit sum of layer 2" (hashes = hashesToLayer 2)
  cover 1 "refused at the root alone" (!accepted && hashes = hashesToRoot)
  classify "refused before any hash" (hashes = 0)

/-- The verifier on any signature in any encoding: the answer of the
specification on the canonical encoding, and a revert on any other. -/
def answersAsSpec (oracle : Oracle) (selector : List UInt8) (bound : Option Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let (change, encoding) ← forAll genCase
  pure do
    let (triple, signed) ← materialize oracle key m change
    -- The specification and the Python on the triple itself.
    let (lean, calls) := runLogged (verify triple.pk triple.m triple.sig)
    let leanInputs ← hashInputs calls
    annotate s!"pk {hex triple.pk}, m {hex triple.m}"
    lean === signed
    classifyStop lean leanInputs.length
    match change with
    | .flip position _ => label s!"changed: {fieldOf position}"
    | _ => pure ()
    let total := match change with
      | .sum _ total => total
      | _ => T
    cover 1 "signed at a digit sum above the target" (total > T)
    cover 1 "signed at a digit sum below the target" (total < T)
    let python ← oracle.ask ["verify", hex triple.pk, hex triple.m, hex triple.sig]
    match python.splitOn "\t" with
    | [answer, inputs] =>
      answer === toString lean
      ensure (parseInputs inputs == some leanInputs) "sphincs.py hashes other inputs than the specification"
    | _ => failWith s!"the oracle answered {python.take 200}"
    if triple.sig.length = SIG then
      let (index, _) := run (digest (triple.sig.take N) (triple.pk.take N) (triple.pk.drop N) triple.m)
      let top := (position index 2).2
      cover 20 "the top leaf is 2^10 or more" (top ≥ 2 ^ 10)
      cover 8 "the top leaf is in the upper half of the top tree"
        (top ≥ 2 ^ (LAYERS.getD 2 0 - 1))
      classify "the top leaf has a low bit set" (top % 2 = 1)
    -- The verifier on the call data.
    let calldata := encode selector triple encoding
    let result ← callVerifier oracle calldata
    -- The bound is for any input: a call that reverts, and one refused before the root, are under it too.
    if let some bound := bound then
      ensure (result.gas + callOverhead ≤ bound)
        s!"the call uses {result.gas + callOverhead} gas, and the bound is {bound}"
    let plain := match encoding with
      | .canonical => true
      | _ => false
    let held := decode selector calldata
    cover 15 "the call is the canonical encoding" held.isSome
    cover 20 "a signature, in an encoding that the verifier refuses"
      (signed && held.isNone)
    classify "a part of another length, in the encoding of the ABI"
      (plain && held.isNone)
    for (field, name) in [(0, "the key"), (1, "the message"),
        (2, "the signature")] do
      cover 1 s!"a signature, with a byte of padding set after {name}"
        (signed && match encoding with
          | .dirty f _ _ => f = field
          | _ => false)
    match held with
    | none =>
      result.status === "revert"
      -- The repository's verifier reads the encoding before its first hash.
      if bound.isSome then result.inputs.length === 0
    | some held =>
      let (lean, calls) := runLogged (verify held.pk held.m held.sig)
      let leanInputs ← hashInputs calls
      cover 5 "the verifier accepts" lean
      result.status === "ok"
      result.output === word (if lean then 1 else 0)
      -- The hashes: those of the specification, in order, and no other.
      ensure (result.inputs == leanInputs)
        s!"the verifier hashes other inputs than the specification: its \
          {result.inputs.length} against {leanInputs.length}"

/-- A signature made for the key whose root differs in one bit reaches the root of the key, so nothing refuses it
but the comparison of the two roots: each bit is compared. -/
def rootCompared (oracle : Oracle) (selector : List UInt8) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let bit ← forAll (Gen.nat (.constant 0 (8 * N - 1)))
  pure do
    let (triple, _) ← materialize oracle key m (.rootBit bit)
    annotate s!"pk {hex triple.pk}, m {hex triple.m}"
    cover 1 "the first byte of the root" (bit / 8 = 0)
    cover 1 "the last byte of the root" (bit / 8 = N - 1)
    let (lean, calls) := runLogged (verify triple.pk triple.m triple.sig)
    lean === false
    (← hashInputs calls).length === hashesToRoot
    let python ← oracle.ask ["verify", hex triple.pk, hex triple.m, hex triple.sig]
    (python.splitOn "\t").head? === some "false"
    let result ← callVerifier oracle (encode selector triple .canonical)
    result.status === "ok"
    result.output === word 0
    result.inputs.length === hashesToRoot

/-- A signature of the key with one bit of the counter of its top layer flipped: the digits of that layer are
others, and their sum is the target once in some thirty. -/
def lastCounterBit (oracle : Oracle) (selector : List UInt8) (key : Key) (m : List UInt8) (bit : Nat) :
    TestT IO Result := do
  let (pk, sig) ← askTriple oracle ["sign", key.name, hex m]
  let other := flipBit sig (layerStart 2 + bit / 8) (bit % 8)
  annotate s!"pk {hex pk}, m {hex m}, the counter of layer 2 is {hex ((other.drop (layerStart 2)).take 4)}"
  let (lean, calls) := runCounted (verify pk m other)
  lean === false
  annotate s!"the specification refuses it after {calls.count} calls of the permutation"
  let result ← callVerifier oracle (encode selector ⟨pk, m, other⟩ .canonical)
  result.status === "ok"
  result.output === word 0
  pure result

/-- A call refused at the counter of its top layer uses no more gas than the
bound under which the Foundry test holds a vector it accepts.  At `1758c48`
it used more than the bound recorded then: finding 1 of findings/evm.md,
fixed upstream by pull request #67. -/
def refusedWithinGasBound (oracle : Oracle) (selector : List UInt8) (bound : Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let bit ← forAll (Gen.nat (.constant 0 31))
  pure do
    let result ← lastCounterBit oracle selector key m bit
    ensure (result.gas + callOverhead ≤ bound)
      s!"the call uses {result.gas + callOverhead} gas, and the bound is {bound}"

/-- Such a call runs no more hashes than a verification.  At `1758c48` it ran more: the same finding. -/
def refusedWithinHashCount (oracle : Oracle) (selector : List UInt8) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let bit ← forAll (Gen.nat (.constant 0 31))
  pure do
    let result ← lastCounterBit oracle selector key m bit
    ensure (result.inputs.length ≤ hashesToRoot)
      s!"the call runs {result.inputs.length} hashes, and a verification is {hashesToRoot}"

/-- What the repository records of a call: its bytes in `scripts/scheme.py`,
the gas under which the Foundry test holds a vector it accepts, and the
least and the most gas that `README.md` gives as measured. -/
structure Figures where
  calldata : Nat
  bound : Nat
  least : Nat
  most : Nat

/-- The figures in the oracle's answer, `name=number` each. -/
def parseFigures (answer : String) : Option Figures := do
  let pairs := (answer.splitOn "\t").filterMap fun pair =>
    match pair.splitOn "=" with
    | [name, value] => value.toNat?.map (name, ·)
    | _ => none
  pure ⟨← pairs.lookup "calldata", ← pairs.lookup "bound",
    ← pairs.lookup "least", ← pairs.lookup "most"⟩

/-- The vectors of the Foundry test, at the size of a call that
`scripts/scheme.py` gives.  With `gasToo`, those it accepts use the least
and the most gas that `README.md` records, and no more than the bound of the
test. -/
def vectors (oracle : Oracle) (selector : List UInt8) (figures : Figures)
    (gasToo : Bool) : Property IO := propertyM do
  pure do
    let counts ← oracle.ask ["counts"]
    let (accepted, refused) ← match (counts.splitOn "\t").map String.toNat? with
      | [some accepted, some refused] => pure (accepted, refused)
      | _ => failWith s!"the oracle answered {counts}"
    ensure (accepted ≥ 9 && refused ≥ 25) s!"the test has {accepted} and {refused} vectors"
    callDataLength === figures.calldata
    let mut gases : List Nat := []
    for (kind, count) in [("vector", accepted), ("rejected", refused)] do
      for i in List.range count do
        let answer ← oracle.ask [kind, toString i]
        match answer.splitOn "\t" with
        | [name, pk, m, sig] =>
          match unhex? pk, unhex? m, unhex? sig with
          | some pk, some m, some sig =>
            annotate name
            let calldata := encode selector ⟨pk, m, sig⟩ .canonical
            calldata.length === figures.calldata
            let result ← callVerifier oracle calldata
            result.status === "ok"
            result.output === word (if kind = "vector" then 1 else 0)
            run (verify pk m sig) === (kind == "vector")
            if kind = "vector" then
              result.inputs.length === hashesToRoot
              gases := (result.gas + callOverhead) :: gases
          | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
        | _ => failWith s!"the oracle answered {answer.take 200}"
    if gasToo then
      annotate s!"the gas of the vectors that are accepted: {gases.reverse}"
      gases.min? === some figures.least
      gases.max? === some figures.most
      ensure (figures.most ≤ figures.bound)
        s!"README.md records {figures.most} gas, over the bound \
          {figures.bound} of the Foundry test"

/-- Digits moved, the first ones first, until they sum to `target`. -/
def toSum (digits : List Nat) (target : Nat) : List Nat :=
  let sum := digits.sum
  if sum ≤ target then
    (digits.foldl (fun (out, need) d => let up := min need (15 - d); (out ++ [d + up], need - up))
      ([], target - sum)).1
  else
    (digits.foldl (fun (out, need) d => let down := min need d; (out ++ [d - down], need - down))
      ([], sum - target)).1

/-- A call that is not static and carries `value` wei. -/
def callWithValue (oracle : Oracle) (calldata : List UInt8) (value : Nat) : TestT IO Result := do
  let answer ← oracle.ask ["callvalue", hex calldata, toString value]
  match answer.splitOn "\t" with
  | [status, output, gas, inputs] =>
    match unhex? output, gas.toNat?, parseInputs inputs with
    | some output, some gas, some inputs => pure ⟨status, output, gas, inputs⟩
    | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
  | _ => failWith s!"the oracle answered {answer.take 200}"

/-- Bytes of padding, set in more than one place: among the bytes after the
key, after the message and after the signature.  An edit is a distance from
the first of those bytes, and a value that is not zero. -/
inductive Dirty where
  /-- The same bytes after the key and after the message, at the same
  distances.  The verifier shifts both words to their padding and takes the
  `or` of them into what makes it revert: with an exclusive or in the place
  of that `or`, these cancel. -/
  | paired (edits : List (Nat × UInt8))
  | afterKey (edits : List (Nat × UInt8))
  | afterMessage (edits : List (Nat × UInt8))
  | afterSignature (edits : List (Nat × UInt8))
  /-- One byte after each of the three. -/
  | each (key message signature : Nat × UInt8)
  deriving Repr

def genDirty : Gen Dirty := do
  let value := Gen.integral (.constant 1 255)
  let within (length : Nat) : Gen (Nat × UInt8) :=
    Prod.mk <$> Gen.nat (.constant 0 (paddingOf length - 1)) <*> value
  let lowBoth := within (max (2 * N) MSG_LEN)
  Gen.frequency [
    (3, .paired <$> Gen.list (.constant 1 4) lowBoth),
    (2, .afterKey <$> Gen.list (.constant 1 4) (within (2 * N))),
    (2, .afterMessage <$> Gen.list (.constant 1 4) (within MSG_LEN)),
    (2, .afterSignature <$> Gen.list (.constant 1 4) (within SIG)),
    (2, .each <$> within (2 * N) <*> within MSG_LEN <*> within SIG)]

/-- Where the padding after the key, the message and the signature starts in
the canonical encoding. -/
def paddingAt : List Nat :=
  [keyAt + 2 * N, messageAt + MSG_LEN, signatureAt + SIG]

/-- The call data with those bytes set. -/
def setDirty (calldata : List UInt8) : Dirty → List UInt8
  | .paired edits => put 0 edits (put 1 edits calldata)
  | .afterKey edits => put 0 edits calldata
  | .afterMessage edits => put 1 edits calldata
  | .afterSignature edits => put 2 edits calldata
  | .each key message signature =>
    put 0 [key] (put 1 [message] (put 2 [signature] calldata))
where
  put (field : Nat) (edits : List (Nat × UInt8)) (bytes : List UInt8) :
      List UInt8 :=
    edits.foldl (fun bytes (k, value) =>
      bytes.modify (paddingAt.getD field 0 + k) fun _ => value) bytes

/-- The call data with bytes of the padding after an argument set, each at
a distance before the last byte of that padding. -/
def setLast (field : Nat) (edits : List (Nat × UInt8))
    (calldata : List UInt8) : List UInt8 :=
  let last := paddingAt.getD field 0 + paddingOf (lengthOf field) - 1
  edits.foldl (fun bytes (k, value) =>
    bytes.modify (last - k) fun _ => value) calldata

/-- A signature of the key, with bytes of padding set in more than one
place: the verifier reverts.  The fourth property sets one such byte in one
field.

The verifier reads the padding after an argument as one word, shifted to its
last byte, and joins the three with an `or`.  Two of them that are equal
cancel in an exclusive or, so each case also sets the same bytes after each
two of the three, counted from the end of the padding: after the signature
it is 12 bytes, and after the key and the message 24. -/
def dirtyBytes (oracle : Oracle) (selector : List UInt8) (bound : Option Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let dirty ← forAll genDirty
  let value : Gen UInt8 := Gen.integral (.constant 1 255)
  let tail ← forAll (Gen.list (.constant 1 4)
    (Prod.mk <$> Gen.nat (.constant 0 (paddingOf SIG - 1)) <*> value))
  pure do
    cover 8 "the same bytes after the key and after the message"
      (match dirty with | .paired _ => true | _ => false)
    cover 4 "bytes after the key"
      (match dirty with | .afterKey _ => true | _ => false)
    cover 4 "bytes after the message"
      (match dirty with | .afterMessage _ => true | _ => false)
    cover 4 "bytes after the signature"
      (match dirty with | .afterSignature _ => true | _ => false)
    cover 4 "a byte after each of the three" (match dirty with | .each .. => true | _ => false)
    let (pk, sig) ← askTriple oracle ["sign", key.name, hex m]
    run (verify pk m sig) === true
    let calldata := encode selector ⟨pk, m, sig⟩ .canonical
    let result ← callVerifier oracle (setDirty calldata dirty)
    result.status === "revert"
    -- The repository's verifier reads the padding before its first hash.
    -- Another verifier may hash first and revert at the end.
    if let some bound := bound then
      ensure (result.gas + callOverhead ≤ bound)
        s!"the call uses {result.gas + callOverhead} gas, and the bound is {bound}"
      result.inputs.length === 0
    -- The same bytes after each two of the three, counted from the last
    -- byte of padding: the words that the verifier joins are then equal.
    for (first, second) in [(0, 1), (0, 2), (1, 2)] do
      let names := [first, second].map fun field =>
        ["the key", "the message", "the signature"].getD field ""
      let result ← callVerifier oracle
        (setLast first tail (setLast second tail calldata))
      ensure (result.status == "revert")
        s!"with the bytes {tail} before the end of the padding after \
          {names} the verifier gives {showAnswer result}"
      if bound.isSome then
        ensure (result.inputs.length == 0)
          s!"with the bytes {tail} before the end of the padding after \
            {names} the verifier runs {result.inputs.length} hashes"

/-- The bits of padding, each set alone in a signature of the key: after
each of the key, the message and the signature, the first, the last, and one
drawn at random.  The verifier reverts on each.

It reads the padding of an argument as one word, shifted right to its last
byte of padding.  A shift one bit too long leaves out the last of those bits,
and only a call that sets that bit alone shows it: the fourth property and
`bytes of padding, set in more than one place` set whole bytes of any value.
The Foundry test sets the first and the last byte of each padding to 1. -/
def oneBitAfter (oracle : Oracle) (selector : List UInt8) (bound : Option Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let bitOf (length : Nat) : Gen Nat :=
    Gen.nat (.constant 0 (8 * paddingOf length - 1))
  let afterKey ← forAll (bitOf (2 * N))
  let afterMessage ← forAll (bitOf MSG_LEN)
  let afterSignature ← forAll (bitOf SIG)
  pure do
    -- A bit is counted from the high bit of the first byte of padding.
    let fields := [("the key", 0, paddingOf (2 * N), afterKey),
      ("the message", 1, paddingOf MSG_LEN, afterMessage),
      ("the signature", 2, paddingOf SIG, afterSignature)]
    let edge (bytes bit : Nat) : Bool := bit < 8 || bit ≥ 8 * (bytes - 1)
    cover 12 "a bit drawn in the first or the last byte of its padding"
      (fields.any fun (_, _, bytes, bit) => edge bytes bit)
    let (pk, sig) ← askTriple oracle ["sign", key.name, hex m]
    run (verify pk m sig) === true
    let calldata := encode selector ⟨pk, m, sig⟩ .canonical
    for (name, field, bytes, drawn) in fields do
      for bit in [0, 8 * bytes - 1, drawn] do
        let first := paddingAt.getD field 0
        let set := calldata.modify (first + bit / 8) (· ^^^ ((128 : Nat) >>> (bit % 8)).toUInt8)
        let result ← callVerifier oracle set
        ensure (result.status == "revert")
          s!"with bit {bit} after {name} set the verifier gives {result.status} {hex result.output}"
        -- As in `bytes of padding, set in more than one place`, the hashes
        -- are held to the repository's verifier alone.
        if let some bound := bound then
          ensure (result.gas + callOverhead ≤ bound)
            s!"the call uses {result.gas + callOverhead} gas, and the bound is {bound}"
          ensure (result.inputs.length == 0)
            s!"with bit {bit} after {name} set the verifier runs \
              {result.inputs.length} hashes before it reverts"

/-- Where the search of a counter starts: at `2^16` or more, and `2^15` or
more below `2^32`.  One counter in some 2,000 has digits that sum to the
target, so the search ends below `2^32`, where a counter of four bytes
ends. -/
def genHighStart : Gen Nat :=
  Gen.choice [
    pure 0xfedcba98,
    (0x01000000 + ·) <$> Gen.nat (.constant 0 0x00ff0000),
    (0x00010000 + ·) <$> Gen.nat (.constant 0 0x00fe0000),
    (0xffff0000 + ·) <$> Gen.nat (.constant 0 0x8000),
    Gen.nat (.constant 0x00010000 0xffff8000)]

/-- Whether the four bytes of a counter are distinct and not 0, as those of the vector of pull request #73. -/
def distinctBytes : List UInt8 → Bool
  | [a, b, c, d] => a != 0 && b != 0 && c != 0 && d != 0 && a != b && a != c && a != d && b != c && b != d && c != d
  | _ => false

/-- A layer of a signature signed again at the first counter from `2^16` on
whose digits sum to the target: the verifier accepts it, at the hashes of the
specification.  A signer's counter is a few hundred, so no other signature
that is accepted has a high byte of a counter set. -/
def highCounter (oracle : Oracle) (selector : List UInt8) (bound : Option Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let layer ← forAll (Gen.nat (.constant 0 2))
  let start ← forAll genHighStart
  pure do
    let (pk, signed) ← askTriple oracle ["sign", key.name, hex m]
    let sig ← oracle.askBytes ["resignfrom", key.name, hex m, hex signed, toString layer, toString start]
    let counter := (sig.drop (layerStart layer)).take 4
    annotate s!"the counter of layer {layer} is {hex counter}"
    for l in List.range 3 do
      cover 12 s!"the counter of layer {l}" (layer = l)
    cover 20 "the top bit of the counter is set" ((counter.getD 0 0).toNat ≥ 0x80)
    cover 15 "the four bytes of the counter are distinct and not 0" (distinctBytes counter)
    ensure (toNat counter ≥ 2 ^ 16) s!"the counter {hex counter} is below 2^16"
    let (lean, calls) := runLogged (verify pk m sig)
    let leanInputs ← hashInputs calls
    lean === true
    ((← oracle.ask ["verify", hex pk, hex m, hex sig]).splitOn "\t").head? === some "true"
    let result ← callVerifier oracle (encode selector ⟨pk, m, sig⟩ .canonical)
    result.status === "ok"
    result.output === word 1
    ensure (result.inputs == leanInputs)
      s!"the verifier hashes other inputs than the specification: its {result.inputs.length} against \
        {leanInputs.length}"
    if let some bound := bound then
      ensure (result.gas + callOverhead ≤ bound)
        s!"the call uses {result.gas + callOverhead} gas, and the bound is {bound}"

/-- A signature of the key in an encoding that the ABI decodes to the same
arguments, which lie elsewhere: in another order after the head, or behind
96 to 2,079 bytes, each offset pointing at its own.  The verifier takes the
canonical encoding alone, and reverts.  In another order the call data has
the canonical length, and nothing but an offset says that it is not.  The
fourth property puts at most 80 bytes before the arguments. -/
def movedArguments (oracle : Oracle) (selector : List UInt8)
    (bound : Option Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let order ← forAll (Gen.element orders)
  let behind ← forAll Gen.bool
  let words ← forAll (Gen.nat (.constant 3 64))
  let more ← forAll (Gen.frequency [(1, pure 0), (1, Gen.nat (.constant 1 31))])
  let fill ← forAll genByte
  pure do
    -- In the canonical order the arguments are always behind bytes.
    let gap := if behind || order == [0, 1, 2] then 32 * words + more else 0
    cover 15 "another order, at the canonical length" (gap = 0)
    cover 4 "the canonical order, behind bytes" (order == [0, 1, 2])
    cover 15 "another order, behind bytes" (order != [0, 1, 2] && gap ≠ 0)
    cover 10 "behind a number of bytes that is not a multiple of 32"
      (gap % 32 ≠ 0)
    let (pk, sig) ← askTriple oracle ["sign", key.name, hex m]
    run (verify pk m sig) === true
    let junk := List.replicate gap fill
    let calldata := encode selector ⟨pk, m, sig⟩ (.moved order junk)
    if gap = 0 then calldata.length === callDataLength
    let result ← callVerifier oracle calldata
    result.status === "revert"
    if let some bound := bound then
      ensure (result.gas + callOverhead ≤ bound)
        s!"the call uses {result.gas + callOverhead} gas, and the bound is {bound}"
      result.inputs.length === 0

/-- A byte of the selector whose eight bits are flipped one at a time, or wei sent with the call. -/
inductive Entry where
  | selectorByte (index : Nat)
  | value (wei : Nat)
  deriving Repr

def genEntry : Gen Entry :=
  Gen.frequency [
    (4, .selectorByte <$> Gen.nat (.constant 0 3)),
    (3, .value <$> Gen.choice [pure 1, pure (10 ^ 18), Gen.nat (.exponential 2 (2 ^ 64 - 1))])]

/-- A valid call reverts with one bit of its selector flipped, and with any value.  The fourth property draws
whole selectors, and calls statically. -/
def entry (oracle : Oracle) (calldata : List UInt8) : Property IO := propertyM do
  let entry ← forAll genEntry
  pure do
    let index := match entry with
      | .selectorByte index => some index
      | .value _ => none
    for i in List.range 4 do
      cover 5 s!"the bits of byte {i} of the selector" (index = some i)
    cover 15 "a call with value" index.isNone
    match entry with
    | .selectorByte index =>
      for bit in List.range 8 do
        annotate s!"bit {bit} of byte {index} of the selector"
        (← callVerifier oracle (flipBit calldata index bit)).status === "revert"
    | .value wei =>
      classify "a call with 1 wei" (wei = 1)
      (← callWithValue oracle calldata wei).status === "revert"

/-- The six words of the head of a call: where each starts in the canonical
encoding, and its name. -/
def headWords : List (Nat × String) :=
  [(4, "the offset of the key"), (36, "the offset of the message"),
    (68, "the offset of the signature"),
    (keyAt - 32, "the length of the key"),
    (messageAt - 32, "the length of the message"),
    (signatureAt - 32, "the length of the signature")]

/-- The call data with one bit flipped.  A bit is counted from the high bit
of the byte at `first`. -/
def flipFrom (calldata : List UInt8) (first bit : Nat) : List UInt8 :=
  calldata.modify (first + bit / 8)
    (· ^^^ ((128 : Nat) >>> (bit % 8)).toUInt8)

/-- Each bit of the selector and of the six words of the head, flipped alone
in a valid call: 1,568 calls, and the verifier reverts on every one before it
hashes, as `decode` takes none of them.

The verifier compares each word whole.  One that compares a word in its low
bytes alone takes a call with a high bit set there, and answers it as the
valid call.  The fourth property puts another value in one word of the head
once in some fifty cases, and the Foundry test flips the lowest bit of each
offset: neither sets a high bit of a word alone but by chance.  Here every
bit is flipped, in every run. -/
def headBits (oracle : Oracle) (selector calldata : List UInt8)
    (bound : Option Nat) : Property IO := propertyM do
  pure do
    let fields := (0, 4, "the selector") ::
      headWords.map fun (first, name) => (first, 32, name)
    let mut taken : List String := []
    let mut calls := 0
    for (first, bytes, name) in fields do
      -- The bits of this field on which the verifier does not revert, or
      -- hashes first, and its answer on the first of them.
      let mut bits : List Nat := []
      let mut answer := ""
      for bit in List.range (8 * bytes) do
        let flipped := flipFrom calldata first bit
        ensure (decode selector flipped).isNone
          s!"`decode` takes a call with bit {bit} of {name} flipped"
        let result ← callVerifier oracle flipped
        calls := calls + 1
        -- The hashes are held to the repository's verifier alone: another
        -- may hash first and revert at the end.
        let hashed := bound.isSome && result.inputs.length != 0
        if result.status != "revert" || hashed then
          if bits.isEmpty then
            answer := s!"{showAnswer result} after \
              {result.inputs.length} hashes"
          bits := bit :: bits
      match bits with
      | [] => pure ()
      | [bit] => taken := s!"bit {bit} of {name}: {answer}" :: taken
      | last :: _ =>
        taken := s!"{bits.length} bits of {name}, from bit \
          {bits.getLastD 0} to bit {last}: {answer} on the first" :: taken
    calls === 8 * (4 + 6 * 32)
    ensure taken.isEmpty
      s!"a bit flipped alone, and the verifier does not revert at once: \
        {"; ".intercalate taken.reverse}"

/-- Bits of a word of the head: any of the 256, or of its last two bytes,
where the canonical values have theirs. -/
def genWordBits : Gen (List Nat) :=
  List.eraseDups <$> Gen.list (.constant 1 4) (Gen.frequency [
    (1, Gen.nat (.constant 240 255)), (1, Gen.nat (.constant 0 255))])

/-- The same bits flipped in more than one word of the head of a valid call:
in each two of the six, and in a set of them that is drawn.  The verifier
reverts on each, before it hashes.

It joins what each word differs by with an `or`.  With an exclusive or in
that place the same difference in two words cancels, and the call is answered
as the valid one; the gas is the same.  Every other property changes one
word of the head, or moves the arguments, which changes the three offsets by
different bits. -/
def headPairs (oracle : Oracle) (selector calldata : List UInt8)
    (bound : Option Nat) : Property IO := propertyM do
  let bits ← forAll genWordBits
  let drawn ← forAll (Gen.list (.constant 3 6) (Gen.nat (.constant 0 5)))
  pure do
    let several := drawn.eraseDups
    cover 20 "the same bits in four or in six words"
      (several.length = 4 || several.length = 6)
    cover 20 "a bit in the last two bytes of a word" (bits.any (· ≥ 240))
    cover 20 "a bit above the last two bytes of a word" (bits.any (· < 240))
    let pairs := (List.range 6).flatMap fun i =>
      ((List.range 6).filter (· > i)).map fun j => [i, j]
    for words in pairs ++ [several] do
      let names := words.map fun i => (headWords.getD i (0, "")).2
      let changed := words.foldl (fun data i =>
        bits.foldl (fun data bit =>
          flipFrom data (headWords.getD i (0, "")).1 bit) data) calldata
      ensure (decode selector changed).isNone
        s!"`decode` takes a call with bits {bits} flipped in {names}"
      let result ← callVerifier oracle changed
      ensure (result.status == "revert")
        s!"with bits {bits} flipped in {names} the verifier gives \
          {showAnswer result}"
      if bound.isSome then
        ensure (result.inputs.length == 0)
          s!"with bits {bits} flipped in {names} the verifier runs \
            {result.inputs.length} hashes before it reverts"

/-- A code of `V` digits whose sum the verifier must refuse or take: the target less 256 or 128, which a sum
  kept in one byte would take for it; next to the target; the target; every digit 0 or every digit 15; any.  And
  any bits after it. -/
def genVerifierCode : Gen (List UInt8) := do
  let any := Gen.list (.singleton V) (Gen.nat (.constant 0 15))
  let digits ← Gen.frequency [
    (2, toSum <$> any <*> pure (T - 256)),
    (1, toSum <$> any <*> pure (T - 128)),
    (2, toSum <$> any <*> Gen.element [T - 1, T + 1]),
    (2, toSum <$> any <*> pure T),
    (2, (List.replicate V ·) <$> Gen.element [0, 15]),
    (2, any)]
  let rest ← Gen.choice [genBytesN (32 - V / 2), pure (List.replicate (32 - V / 2) 0),
    pure (List.replicate (32 - V / 2) 0xFF)]
  pure (((List.range (V / 2)).map fun i => (16 * digits.getD (2 * i) 0 + digits.getD (2 * i + 1) 0).toUInt8) ++ rest)

/-- The digit sum of the verifier itself, which it takes in lanes.  No
signature has a sum far from the target.  Here the oracle gives the verifier
a code in the place of the encoding hash of the bottom layer: it goes on to
the chains when the digits sum to the target, and else refuses there, after
the hashes before its chains. -/
def verifierDigitSum (oracle : Oracle) (calldata : List UInt8) :
    Property IO := propertyM do
  let code ← forAllWith hex genVerifierCode
  pure do
    let h := toNat code
    let plain := ((List.range V).map fun i => h / 2 ^ (256 - 4 * (i + 1)) % 16).sum
    cover 8 "the sum is the target less 256" (plain + 256 = T)
    cover 8 "the sum is next to the target" (plain + 1 = T || plain = T + 1)
    cover 8 "the sum is the target" (plain = T)
    cover 4 "every digit is 0, or every digit is 15" (plain = 0 || plain = 15 * V)
    cover 15 "the bits after the code are set" ((code.drop (V / 2)).all (· == 0xFF))
    let answer ← oracle.ask ["codecall", hex calldata, hex code]
    match answer.splitOn "\t" with
    | [status, output, _, hashes] =>
      match unhex? output, hashes.toNat? with
      | some output, some hashes =>
        status === "ok"
        if plain = T then
          ensure (hashes > hashesToLayer 0) s!"a code of sum {T} is refused after {hashes} hashes"
        else
          output === word 0
          hashes === hashesToLayer 0
      | _, _ => failWith s!"the oracle answered {answer.take 200}"
    | _ => failWith s!"the oracle answered {answer.take 200}"

end EvmProperty

open EvmProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args
  let select ← Selection.fromEnv
  let oracle ← Oracle.start "evm"
  let some selector := unhex? (← oracle.askIO ["selector"])
    | throw (IO.userError "the oracle gave no selector")
  let some figures := parseFigures (← oracle.askIO ["figures"])
    | throw (IO.userError "the oracle gave no figures")
  let bound := figures.bound
  -- A valid call: the first vector of the Foundry test.
  let some valid := (match (← oracle.askIO ["vector", "0"]).splitOn "\t" with
      | [_, pk, m, sig] =>
        (fun pk m sig => encode selector ⟨pk, m, sig⟩ .canonical) <$>
          unhex? pk <*> unhex? m <*> unhex? sig
      | _ => none)
    | throw (IO.userError "the oracle gave no vector")
  -- Another bytecode in the verifier's place has the same answers, and a gas of its own.
  let mode ← Mode.fromEnv
  -- A shrink of these signs and calls again, half a second each: a hundred are enough to read a failure.
  let slow := 100
  -- The number of cases from which a run is asked the share of each kind.  `withCoverFrom` counts the tests of
  -- its own property, so one that runs a quarter of the cases is asked from the tests it runs at that number.
  let long := 300
  let quarterOf (cases : Nat) : Nat := max 25 (cases / 4)
  let quarter := quarterOf cases
  let game := ("what the keys have signed is what the three verifiers take", signed mode ⟨oracle, selector⟩ cases)
  if (← IO.getEnv "LEANSPHINCS_VERIFIER_RUNTIME").isSome then
    let ok ← checkGroup "evm, another bytecode" [
      ("the vectors of the Foundry test",
        (vectors oracle selector figures false).withTests 1),
      ("the digit sum of the verifier, on a code in the place of a hash",
        ((verifierDigitSum oracle valid).withTests cases).withCoverFrom long),
      ("a selector one bit away, and a call with value, revert",
        ((entry oracle valid).withTests cases).withCoverFrom long),
      ("each bit of the selector and of the head, flipped alone, reverts",
        (headBits oracle selector valid none).withTests 1),
      ("the same bits, flipped in more than one word of the head, revert",
        ((headPairs oracle selector valid none).withTests
          cases).withCoverFrom long),
      ("the verifier answers as the specification, hash by hash",
        (((answersAsSpec oracle selector none).withTests cases).withCoverFrom long).withShrinks slow),
      ("bytes of padding, set in more than one place, revert",
        (((dirtyBytes oracle selector none).withTests quarter).withCoverFrom (quarterOf long)).withShrinks slow),
      ("each bit of padding, set alone, reverts",
        (((oneBitAfter oracle selector none).withTests quarter).withCoverFrom (quarterOf long)).withShrinks slow),
      ("a signature at a counter of 2^16 or more is accepted",
        (((highCounter oracle selector none).withTests quarter).withCoverFrom (quarterOf long)).withShrinks slow),
      ("a signature whose arguments lie elsewhere reverts",
        (((movedArguments oracle selector none).withTests
          quarter).withCoverFrom (quarterOf long)).withShrinks slow),
      ("a root one bit from the key's is refused",
        (((rootCompared oracle selector).withTests cases).withCoverFrom long).withShrinks slow),
      ("a refused call runs no more hashes than a verification",
        ((refusedWithinHashCount oracle selector).withTests cases).withShrinks slow),
      game] select
    return if ok then 0 else 1
  let ok ← checkGroup "evm" [
    ("the vectors of the Foundry test, and the gas that the README records",
      (vectors oracle selector figures true).withTests 1),
    ("the digit sum of the verifier, on a code in the place of a hash",
      ((verifierDigitSum oracle valid).withTests cases).withCoverFrom long),
    ("a selector one bit away, and a call with value, revert",
      ((entry oracle valid).withTests cases).withCoverFrom long),
    ("each bit of the selector and of the head, flipped alone, reverts",
      (headBits oracle selector valid (some bound)).withTests 1),
    ("the same bits, flipped in more than one word of the head, revert",
      ((headPairs oracle selector valid (some bound)).withTests
        cases).withCoverFrom long),
    ("the verifier answers as the specification, hash by hash",
      (((answersAsSpec oracle selector (some bound)).withTests cases).withCoverFrom long).withShrinks slow),
    ("bytes of padding, set in more than one place, revert",
      (((dirtyBytes oracle selector (some bound)).withTests quarter).withCoverFrom (quarterOf long)).withShrinks slow),
    ("each bit of padding, set alone, reverts",
      (((oneBitAfter oracle selector (some bound)).withTests quarter).withCoverFrom (quarterOf long)).withShrinks slow),
    ("a signature at a counter of 2^16 or more is accepted",
      (((highCounter oracle selector (some bound)).withTests quarter).withCoverFrom (quarterOf long)).withShrinks slow),
    ("a signature whose arguments lie elsewhere reverts",
      (((movedArguments oracle selector (some bound)).withTests
        quarter).withCoverFrom (quarterOf long)).withShrinks slow),
    ("a root one bit from the key's is refused",
      (((rootCompared oracle selector).withTests cases).withCoverFrom long).withShrinks slow),
    -- These two failed at `1758c48`: finding 1 of findings/evm.md.
    ("a refused call uses no more gas than the bound of the Foundry test",
      ((refusedWithinGasBound oracle selector bound).withTests cases).withShrinks slow),
    ("a refused call runs no more hashes than a verification",
      ((refusedWithinHashCount oracle selector).withTests cases).withShrinks slow),
    ("the gas of a frame is the most of its stage, less what its digest and \
      digits save",
      (((gasAsModel oracle selector).withTests cases).withCoverFrom
        long).withShrinks slow),
    ("a call answers on the gas that it uses, and runs out on any less",
      (((runsOnItsGas oracle selector).withTests quarter).withCoverFrom
        (quarterOf long)).withShrinks slow),
    ("the gas of the vectors of the Foundry test, of the frame alone",
      (fixtureGas oracle selector).withTests 1),
    game] select
  pure (if ok then 0 else 1)
