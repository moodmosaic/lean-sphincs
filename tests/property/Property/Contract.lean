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
  each byte of the verifier, and nothing on any less;
* the library takes an account whose code is the verifier and no other,
  by what EXTCODEHASH gives for it;
* a caller that holds 82,353 gas before a static call of the warm verifier
  forwards 80,968, the most that a frame of the verifier uses, and one that
  holds a gas less forwards less;
* from Shanghai on every fork gives the same answer for the same gas, and
  before it none runs the first `PUSH0`.

```
lake exe contract-property        # 100 cases of each.
lake exe contract-property 2000
```

The library is run as Foundry compiled it, in the test contract of
`evm/test/LeanSphincs.t.sol`: `forge build` in `evm/` comes first.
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

/-- An account that the library is asked about. -/
inductive Account where
  | verifier
  | absent
  /-- A balance and no code. -/
  | empty
  | changed (position : Nat) (mask : UInt8)
  | added (position : Nat) (byte : UInt8)
  | cut (position : Nat)
  | initcode
  /-- The delegation of EIP-7702 to the verifier: `ef0100` and its
  address. -/
  | delegated
  | other (code : List UInt8)
  deriving Repr

def genAccount (s : Setup) : Gen Account :=
  let size := s.runtime.length
  Gen.frequency [
    (4, pure .verifier),
    (1, pure .absent),
    (1, pure .empty),
    (4, .changed <$> Gen.nat (.constant 0 (size - 1)) <*>
      Gen.frequency [
        (1, (fun (k : UInt8) => 1 <<< k) <$> Gen.integral (.constant 0 7)),
        (1, Gen.integral (.constant 1 255))]),
    (2, .added <$> Gen.frequency [(1, pure 0), (1, pure size),
      (1, Gen.nat (.constant 0 size))] <*> genByte),
    (2, .cut <$> Gen.frequency [(1, pure 0), (1, pure (size - 1)),
      (1, Gen.nat (.constant 0 (size - 1)))]),
    (1, pure .initcode),
    (2, pure .delegated),
    (1, .other <$> genBytes (.linear 1 64))]

def Account.code (s : Setup) : Account → Option (List UInt8)
  | .verifier => some s.runtime
  | .absent => none
  | .empty => some []
  | .changed position mask => some (s.runtime.modify position (· ^^^ mask))
  | .added position byte =>
    some (s.runtime.take position ++ byte :: s.runtime.drop position)
  | .cut position => some (s.runtime.eraseIdx position)
  | .initcode => some s.initcode
  | .delegated => some ([0xef, 0x01, 0x00] ++ s.verifier)
  | .other code => some code

/-- The library takes an account when its code is the verifier, and no
other: none, one with no code, the verifier with a byte changed, added or
cut, the initcode, and an account that delegates to the verifier.  It
refuses with the hash that EXTCODEHASH gives, which is the Keccak-256 of the
code, of nothing for an account with no code, and zero for no account.

A call of the account that delegates runs the verifier, and answers as it:
the library refuses an address that verifies. -/
def codeHash (s : Setup) : Property IO := propertyM do
  let account ← forAll (genAccount s)
  pure do
    let code := account.code s
    let isVerifier := code == some s.runtime
    cover 15 "the verifier" isVerifier
    cover 20 "the verifier with a byte changed, added or cut"
      (match account with
        | .changed .. | .added .. | .cut .. => true
        | _ => false)
    cover 3 "no account, or one with no code" (code.all (·.isEmpty))
    cover 3 "an account that delegates to the verifier"
      (match account with
        | .delegated => true
        | _ => false)
    let hash := match code with
      | none => word 0
      | some code => run (keccak256 code)
    ensure ((hash == s.codehash) == isVerifier)
      "the hash of the library is not that of the verifier alone"
    let asked := match code with
      | none => "none"
      | some code => hex code
    let answer ← s.oracle.ask ["hash", asked]
    let address := List.replicate 12 0 ++ s.target
    let error := "InvalidVerifierCodehash(address,bytes32,bytes32)"
    let refusal := (run (keccak256 error.toUTF8.toList)).take 4 ++
      address ++ hash ++ s.codehash
    match answer.splitOn "\t" with
    | [seen, status, output] =>
      seen === hex hash
      if isVerifier then
        status === "ok"
        output === hex address
      else
        status === "revert"
        output === hex refusal
    | _ => failWith s!"the oracle answered {answer.take 200}"
    if let .delegated := account then
      let calldata ← callData s (.vector true 0)
      let direct ← callVerifier s.oracle calldata
      let answer ← s.oracle.ask ["forward", "3000000", toString gasBound,
        asked, hex calldata]
      match answer.splitOn "\t" with
      | [status, success, _, output, _, _, used, frame] =>
        status === "ok"
        success === "1"
        output === hex direct.output
        used === toString direct.gas
        frame === direct.status
      | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The gas that a caller holds before its call. -/
inductive Held where
  /-- A number of the statement. -/
  | stated (gas : Nat)
  /-- The least that forwards the gas of the call, less 3 and more
  `offset`. -/
  | near (offset : Nat)
  | any (gas : Nat)
  deriving Repr

/-- The gas operand of the call. -/
inductive Operand where
  | all
  /-- The gas of the call, less 3 and more `offset`. -/
  | near (offset : Nat)
  | any (gas : Nat)
  deriving Repr

/-- What a call instruction charges for a warm account. -/
def warmGas : Nat := 100

/-- The gas that a frame gets from a caller that holds `held` before a
static call of a warm account: all but a 64th of what is left after the
call is paid for, and no more than the operand. -/
def forwarded (held operand : Nat) : Nat :=
  let left := held - warmGas
  min operand (left - left / 64)

/-- The least gas to hold that forwards `gas`. -/
def leastHeld (gas : Nat) : Nat := Id.run do
  let mut held := gas + warmGas
  while forwarded held (2 ^ 256 - 1) < gas do
    held := held + 1
  return held

/-- What the caller of the oracle uses after its call. -/
def callerAfter : Nat := 19

/-- The frame of the verifier gets the gas of EIP-150, on any gas held and
any operand, and answers when that is the gas of its call or more; on less
it runs out, and the caller sees a call that failed.

The numbers of the statement: 82,353 held is the least that forwards
80,968, and 81,068, which is 80,968 and the 100 of the call, forwards
79,703. -/
def forwarding (s : Setup) : Property IO := propertyM do
  let call ← forAll (genCall s)
  let held ← forAll (Gen.frequency [
    (3, Held.stated <$> Gen.element [82353, 82352, 81068]),
    (4, Held.near <$> Gen.nat (.constant 0 6)),
    (2, Held.any <$> Gen.nat (.constant 0 200000)),
    (1, Held.any <$> genNatBits 24)])
  let operand ← forAll (Gen.frequency [
    (5, pure Operand.all),
    (2, Operand.near <$> Gen.nat (.constant 0 6)),
    (1, Operand.any <$> Gen.nat (.constant 0 200000))])
  pure do
    leastHeld gasBound === 82353
    forwarded 82353 (2 ^ 256 - 1) === gasBound
    forwarded 82352 (2 ^ 256 - 1) === gasBound - 1
    forwarded (gasBound + warmGas) (2 ^ 256 - 1) === 79703
    let calldata ← callData s call
    let direct ← callVerifier s.oracle calldata
    let held := match held with
      | Held.stated gas => gas
      | Held.near offset => leastHeld direct.gas - 3 + offset
      | Held.any gas => gas
    let operand := match operand with
      | Operand.all => 2 ^ 256 - 1
      | Operand.near offset => direct.gas - 3 + offset
      | Operand.any gas => gas
    let gets := forwarded held operand
    cover 2 "82,353 held, and 80,968 forwarded"
      (held = 82353 && gets = gasBound)
    cover 2 "82,352 held, and 80,967 forwarded"
      (held = 82352 && gets + 1 = gasBound)
    cover 2 "81,068 held, and 79,703 forwarded"
      (held = 81068 && gets = 79703)
    cover 10 "the frame gets the gas of its call, or more"
      (held ≥ warmGas && gets ≥ direct.gas)
    cover 10 "the frame gets less than the gas of its call"
      (held ≥ warmGas && gets < direct.gas)
    cover 2 "the frame gets exactly the gas of its call"
      (held ≥ warmGas && gets = direct.gas)
    cover 2 "the frame gets one gas less than its call uses"
      (held ≥ warmGas && gets + 1 = direct.gas)
    cover 5 "the operand is what bounds the gas" (operand < 2 ^ 255)
    let answer ← s.oracle.ask ["forward", toString held, toString operand,
      "-", hex calldata]
    match answer.splitOn "\t" with
    | [status, success, size, output, seen, given, used, frame] =>
      seen === toString held
      if held < warmGas then
        status === "halt:OutOfGasError"
        given === "-"
      else
        given === toString gets
        let answers := gets ≥ direct.gas
        let uses := if answers then direct.gas else gets
        used === toString uses
        frame === (if answers then direct.status else "halt:OutOfGasError")
        -- What the caller has left for its last instructions.
        if held - warmGas - uses ≥ callerAfter then
          status === "ok"
          let returns := answers && direct.status == "ok"
          success === (if returns then "1" else "0")
          size === (if returns then "32" else "0")
          if returns then output === hex direct.output
        else
          status === "halt:OutOfGasError"
    | _ => failWith s!"the oracle answered {answer.take 200}"

/-- Every fork from Shanghai on gives the answer of Prague for a call, in
the same gas, and runs the initcode as it; every fork before halts at the
first `PUSH0`, which it does not have: the second instruction of the
verifier, and in the initcode the instruction at 10, or at 15 with value. -/
def onForks (s : Setup) : Property IO := propertyM do
  let call ← forAll (genCall s)
  let value ← forAll genValue
  let appended ← forAllWith hex genFew
  pure do
    let calldata ← callData s call
    let direct ← callVerifier s.oracle calldata
    let first := s.forks.idxOf "shanghai"
    ensure (first < s.forks.length && s.forks.contains "prague")
      s!"the execution specs have the forks {s.forks}"
    cover 30 "a call that is answered" (direct.status == "ok")
    cover 10 "a call that reverts" (direct.status == "revert")
    cover 10 "the initcode with value" (value ≠ 0)
    for (name, i) in s.forks.zipIdx do
      annotate name
      let answer ← s.oracle.ask ["forkcall", name, hex calldata]
      let init ← s.oracle.ask ["init", name, toString value, "100000",
        "0", hex appended, "-"]
      match answer.splitOn "\t", init.splitOn "\t" with
      | [status, output, gas, pc, byte],
          [made, code, used, kept, initPc, initByte] =>
        kept === "1"
        if i ≥ first then
          [status, output, gas, pc, byte] === [direct.status,
            hex direct.output, toString direct.gas, "-", "-"]
          if value = 0 then
            ensure (unhex? code == some s.runtime)
              s!"on {name} the initcode returns other bytes"
            [made, used, initPc] === ["ok", toString initGas, "-"]
          else
            [made, code, used, initPc] ===
              ["revert", "-", toString valueGas, "-"]
        else
          [status, output, pc, byte] ===
            ["halt:InvalidOpcode", "-", "1", "95"]
          [made, code, used, initPc, initByte] === ["halt:InvalidOpcode",
            "-", "100000", if value = 0 then "10" else "15", "95"]
      | _, _ => failWith s!"the oracle answered {answer.take 200}, \
          {init.take 200}"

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
  let quarter := max 25 (cases / 4)
  let ok ← checkGroup "contract" [
    ("a frame of the initcode returns the verifier for 2,180 gas, and \
      reverts for 20 with value",
      ((initcodeFrame s).withTests cases).withCoverFrom long),
    ("a creation leaves the verifier when its frame has 2,074,580 gas, and \
      nothing on less",
      ((creation s).withTests cases).withCoverFrom long),
    ("the library takes the account whose code is the verifier, and no \
      other",
      ((codeHash s).withTests cases).withCoverFrom long),
    ("a caller forwards the gas of EIP-150: 82,353 held is the least that \
      forwards 80,968",
      ((forwarding s).withTests cases).withCoverFrom long),
    ("every fork from Shanghai on answers as Prague, and none before runs \
      PUSH0",
      ((onForks s).withTests quarter).withCoverFrom long)] select
  pure (if ok then 0 else 1)
