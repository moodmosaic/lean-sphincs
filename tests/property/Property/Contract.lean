import Property.Evm.Call

/-!
# The verifier as a contract

`evm/bytecode/leansphincs_initcode.hex` is a constructor of 18 bytes before
the verifier, and `evm/src/LeanSphincs.sol` a library that takes an address
when the hash of its code is `RUNTIME_CODEHASH`.  Pull request #154 of the
repository proves what the two bytecodes do on a model of the EVM; here the
Python execution specs run the same bytes (`oracle/contract.py`), and each
number of those statements is held to what they do:

* a frame of the initcode returns the verifier for 2,180 gas, and with
  value reverts for 20: on any gas, with bytes after it, and in a static
  frame;
* a creation from it, by a transaction, by CREATE and by CREATE2, leaves
  the verifier at the address when its frame has 2,180 gas and 200 more for
  each byte of the verifier, and nothing on any less.

```
lake exe contract-property        # 100 cases of each.
lake exe contract-property 2000
```
-/

open Hedgehog Support

namespace ContractProperty

open leanSphincs leanSphincs.Spec EvmProperty

/-- What every property asks of the oracle once. -/
structure Setup where
  oracle : Oracle
  selector : List UInt8
  runtime : List UInt8
  initcode : List UInt8
  /-- `RUNTIME_CODEHASH` of the library. -/
  codehash : List UInt8
  /-- Where the oracle keeps the verifier, and the account it is asked
  about. -/
  verifier : List UInt8
  target : List UInt8
  /-- The vectors of the Foundry test that are accepted, and refused. -/
  accepted : Nat
  refused : Nat
  /-- The forks of the execution specs, the oldest first. -/
  forks : List String

/-- The gas of a frame of the initcode, and of one with value. -/
def initGas : Nat := 2180
def valueGas : Nat := 20

/-- The gas of a creation: the frame, and 200 for each byte it leaves. -/
def creationGas (s : Setup) : Nat := initGas + 200 * s.runtime.length

/-- The most gas that a frame of the verifier uses. -/
def gasBound : Nat := 80968

/-- A call of the verifier: a vector of the Foundry test, one with a byte
of padding set, or bytes. -/
inductive Call where
  | vector (accepted : Bool) (index : Nat)
  | dirty (index field : Nat)
  | junk (bytes : List UInt8)
  deriving Repr

def genCall (s : Setup) : Gen Call :=
  Gen.frequency [
    (3, .vector true <$> Gen.nat (.constant 0 (s.accepted - 1))),
    (2, .vector false <$> Gen.nat (.constant 0 (s.refused - 1))),
    (1, .dirty <$> Gen.nat (.constant 0 (s.accepted - 1)) <*>
      Gen.nat (.constant 0 2)),
    (1, .junk <$> genBytes (.linear 0 100))]

def callData (s : Setup) : Call → TestT IO (List UInt8)
  | .vector accepted index => do
    pure (encode s.selector (← vector accepted index) .canonical)
  | .dirty index field => do
    pure (encode s.selector (← vector true index) (.dirty field 0 1))
  | .junk bytes => pure bytes
where
  vector (accepted : Bool) (index : Nat) : TestT IO Triple := do
    let kind := if accepted then "vector" else "rejected"
    let answer ← s.oracle.ask [kind, toString index]
    match answer.splitOn "\t" with
    | [_, pk, m, sig] =>
      match unhex? pk, unhex? m, unhex? sig with
      | some pk, some m, some sig => pure ⟨pk, m, sig⟩
      | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
    | _ => failWith s!"the oracle answered {answer.take 200}"

/-- An amount of wei: none, most often. -/
def genValue : Gen Nat :=
  Gen.frequency [(3, pure 0), (1, pure 1), (1, genNatBits 64)]

/-- Bytes after the initcode, or call data for it: none, or a few. -/
def genFew : Gen (List UInt8) :=
  Gen.frequency [(1, pure []), (1, genBytes (.linear 1 64))]

/-- A gas within 3 of another. -/
def genAround (gas : Nat) : Gen Nat := Gen.nat (.constant (gas - 3) (gas + 3))

/-- A frame of the initcode with no value returns the verifier, byte for
byte, for 2,180 gas; one with value reverts with no output for 20.  On less
gas it runs out, and in each case the state and the substate are as before.
Bytes after the initcode, call data and a static frame change nothing. -/
def initcodeFrame (s : Setup) : Property IO := propertyM do
  let value ← forAll genValue
  let gas ← forAll (Gen.frequency [(3, genAround initGas),
    (3, genAround valueGas), (2, Gen.nat (.constant 0 5000)),
    (1, genNatBits 24)])
  let static ← forAll Gen.bool
  let appended ← forAllWith hex genFew
  let data ← forAllWith hex genFew
  pure do
    let need := if value = 0 then initGas else valueGas
    cover 8 "no value, and the gas of the frame or more"
      (value = 0 && gas ≥ need)
    cover 4 "no value, and less gas" (value = 0 && gas < need)
    cover 4 "value, and the gas of the revert or more"
      (value ≠ 0 && gas ≥ need)
    cover 2 "value, and less gas" (value ≠ 0 && gas < need)
    cover 2 "exactly the gas that the frame uses" (gas = need)
    cover 2 "one gas less than the frame uses" (gas + 1 = need)
    cover 20 "bytes after the initcode" (!appended.isEmpty)
    cover 20 "a static frame" static
    let answer ← s.oracle.ask ["init", "prague", toString value,
      toString gas, if static then "1" else "0", hex appended, hex data]
    match answer.splitOn "\t" with
    | [status, output, used, kept, _, _] =>
      kept === "1"
      if gas < need then
        status === "halt:OutOfGasError"
        output === "-"
        used === toString gas
      else if value = 0 then
        status === "ok"
        ensure (unhex? output == some s.runtime)
          s!"the initcode returns other bytes than the verifier: \
            {output.length / 2} of them"
        used === toString initGas
      else
        status === "revert"
        output === "-"
        used === toString valueGas
    | _ => failWith s!"the oracle answered {answer.take 200}"

/-- How a contract is created. -/
inductive How where
  | tx
  | create
  | create2
  /-- By CREATE, in a contract that was called statically. -/
  | static
  deriving Repr, BEq

def How.name : How → String
  | .tx => "tx"
  | .create => "create"
  | .create2 => "create2"
  | .static => "static"

/-- A creation from the initcode leaves the verifier at its address when
its frame has the gas of the initcode and of the deposit, 2,074,580, and
then uses exactly that; on any less, and with value, it leaves no code.  The
code it leaves has the hash that the library asks for, and answers a call
as the verifier that the other drivers run.

The creation is a transaction, CREATE or CREATE2 with any salt, with bytes
after the initcode or none.  A contract that was called statically creates
nothing.  A transaction pays at least the floor of its call data, so one
with less gas than that is not taken. -/
def creation (s : Setup) : Property IO := propertyM do
  let how ← forAll (Gen.element [How.tx, .create, .create2, .create2,
    .static])
  let salt ← forAllWith hex (Gen.frequency [
    (1, pure (List.replicate 32 0)), (3, genBytesN 32)])
  let value ← forAll genValue
  let full := creationGas s
  let gas ← forAll (Gen.frequency [(5, genAround full),
    (2, genAround initGas), (2, genAround valueGas),
    (2, Gen.nat (.constant 0 3000000)), (1, (full + ·) <$> genNatBits 20)])
  let appended ← forAllWith hex genFew
  let call ← forAll (genCall s)
  pure do
    let calldata ← callData s call
    let deploys := value = 0 && gas ≥ full
    -- A frame that returns the code and cannot pay for it loses its gas.
    let uses := if deploys then full
      else if value = 0 then gas else min gas valueGas
    cover 8 "the verifier is created" (deploys && how != .static)
    cover 1 "exactly the gas of a creation" (gas = full && value = 0)
    cover 1 "one gas less than a creation" (gas + 1 = full && value = 0)
    cover 3 "the initcode returns, and the deposit is not paid"
      (value = 0 && gas ≥ initGas && gas < full)
    cover 5 "a creation with value" (value ≠ 0)
    for kind in [How.tx, .create, .create2, .static] do
      cover 8 s!"by {kind.name}" (how == kind)
    cover 10 "by CREATE2, at the salt of zero or at another"
      (how == .create2)
    let answer ← s.oracle.ask ["create", how.name, hex salt,
      toString value, toString gas, hex appended, hex calldata]
    match answer.splitOn "\t" with
    | [status, result, address, given, used, floor, code, after] =>
      if how == .static then
        status === "halt:WriteInStaticContext"
        code === "-"
      else if how == .tx && gas < floor.toNat?.getD 0 then
        status === "InsufficientTransactionGasError"
      else
        status === "ok"
        given === toString gas
        let floor := if how == .tx then floor.toNat?.getD 0 else 0
        used === toString (max uses floor)
        if how != .tx then
          result === (if deploys then hex (List.replicate 12 0) ++ address
            else hex (word 0))
        if deploys then
          ensure (unhex? code == some s.runtime)
            s!"the creation leaves other code than the verifier: \
              {code.length / 2} bytes"
          run (keccak256 s.runtime) === s.codehash
          let direct ← callVerifier s.oracle calldata
          after === s!"{direct.status},{hex direct.output},{direct.gas}"
        else
          code === "-"
    | _ => failWith s!"the oracle answered {answer.take 200}"

end ContractProperty

open ContractProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args
  let select ← Selection.fromEnv
  let oracle ← Oracle.start "contract"
  let bytes (words : List String) : IO (List UInt8) := do
    let answer ← oracle.askIO words
    match unhex? answer with
    | some bytes => pure bytes
    | none => throw (IO.userError s!"the oracle answered {answer.take 200}")
  let addresses := (← oracle.askIO ["addresses"]).splitOn "\t"
  let (verifier, target) ← match addresses.map unhex? with
    | [some verifier, some target] => pure (verifier, target)
    | _ => throw (IO.userError "the oracle gave no addresses")
  let counts := (← oracle.askIO ["counts"]).splitOn "\t"
  let (accepted, refused) ← match counts.map String.toNat? with
    | [some accepted, some refused] => pure (accepted, refused)
    | _ => throw (IO.userError "the oracle gave no counts")
  let s : Setup := {
    oracle, selector := ← bytes ["selector"], runtime := ← bytes ["runtime"],
    initcode := ← bytes ["initcode"], codehash := ← bytes ["codehash"],
    verifier, target, accepted, refused,
    forks := (← oracle.askIO ["forks"]).splitOn "\t" }
  -- The number of cases from which a run is asked the share of each kind.
  let long := 300
  let ok ← checkGroup "contract" [
    ("a frame of the initcode returns the verifier for 2,180 gas, and \
      reverts for 20 with value",
      ((initcodeFrame s).withTests cases).withCoverFrom long),
    ("a creation leaves the verifier when its frame has 2,074,580 gas, and \
      nothing on less",
      ((creation s).withTests cases).withCoverFrom long)] select
  pure (if ok then 0 else 1)
