import Property.Evm.Call

/-!
# The gas of the verifier

A frame of the verifier uses a gas that its call data alone decides, and
never more than 80,968.  Pull request #154 of the repository proves that
bound of this bytecode on a model of the EVM, with the parts it is made of;
here the execution specs run the same bytes, and each number is held to
what they charge:

* 188 for a call that reverts, and 184 when the frame has taken its call
  data;
* 22,659 at most for the `K` FORS trees, and 17,374 at most for the chains
  of a one-time key;
* 80,968 at most for the frame.

Nothing in the verifier branches on a secret or on the gas, so the gas of a
frame is the most of the stage it stops at, less what its digest and its
digits save:

* 3 for each bit set in a FORS index or in the leaf of a layer: the two
  children of a node are hashed in the order of that bit, and one order
  takes a swap less;
* 1 for each digit 0 of a one-time signature: the first step of a chain
  pushes its position with `PUSH0`.

The frame that uses the bound has a digest with none of those 200 bits set
and three one-time signatures with no digit 0.  No signer finds one: the
bound is met by the model, and by no call that is drawn.
-/

open Hedgehog Support

namespace EvmProperty

open leanSphincs leanSphincs.Spec

/-- The most gas that a frame of the verifier uses. -/
def gasBound : Nat := 80968

/-- The gas that a frame has used when it has taken its call data. -/
def dispatchGas : Nat := 184

/-- The gas of a frame that reverts. -/
def revertGas : Nat := 188

/-- The most gas of the `K` FORS trees. -/
def treesGas : Nat := 22659

/-- The most gas of the chains of a one-time key. -/
def chainsGas : Nat := 17374

/-- The last chain of the first one-time key reads a word of memory that
no instruction before it has touched: the growth is charged there, among
the chains of the bottom layer. -/
def firstKeyGrows : Nat := 4

/-- The most gas of a frame that refuses at the digit sum of a layer.  The
statement gives no such number: these are measured, and fit every call. -/
def gasToLayer : Nat → Nat
  | 0 => 23483
  | 1 => 42215
  | _ => 60788

/-- The bits set in a number below `2^32`. -/
def ones (n : Nat) : Nat :=
  ((List.range 32).filter fun i => n / 2 ^ i % 2 = 1).length

/-- The gas of a call that the verifier takes. -/
structure GasModel where
  frame : Nat
  trees : Nat
  /-- The chains of each one-time key whose digits sum to the target. -/
  chains : List Nat
  /-- The layer whose digit sum refuses the call. -/
  refusedAt : Option Nat
  deriving Repr

/-- The gas of a verification, from its arguments and from the inputs of
the hashes of the specification: the digest gives the 200 bits, and the
encoding hash of each layer its digits. -/
def gasModel (t : Triple) (inputs : List (List UInt8)) : GasModel :=
  Id.run do
    let (index, indices) :=
      run (digest (t.sig.take N) (t.pk.take N) (t.pk.drop N) t.m)
    let mut saved := 3 * (indices.map ones).sum
    let trees := treesGas - saved
    let mut chains : List Nat := []
    for layer in List.range LAYERS.length do
      let input := inputs.getD (hashesToLayer layer - 1) []
      let h := toNat (run (keccak256 input))
      let digits := (List.range V).map fun i =>
        h / 2 ^ (256 - 4 * (i + 1)) % 16
      if digits.sum != T then
        return ⟨gasToLayer layer - saved, trees, chains, some layer⟩
      let zeros := (digits.filter (· == 0)).length
      let grows := if layer = 0 then firstKeyGrows else 0
      chains := chains ++ [chainsGas - zeros + grows]
      saved := saved + zeros + 3 * ones (position index layer).2
    return ⟨gasBound - saved, trees, chains, none⟩

/-- A frame of the verifier, and the gas of its stages. -/
structure Stages where
  result : Result
  /-- The state and the substate are as before the frame. -/
  kept : Bool
  dispatch : Option Nat
  trees : Option Nat
  chains : List Nat

def callStages (oracle : Oracle) (calldata : List UInt8) :
    TestT IO Stages := do
  let answer ← oracle.ask ["stages", hex calldata]
  let number? (text : String) : Option (Option Nat) :=
    if text = "-" then some none else some <$> text.toNat?
  let numbers? (text : String) : Option (List Nat) :=
    if text = "-" then some [] else (text.splitOn ",").mapM String.toNat?
  match answer.splitOn "\t" with
  | [status, output, gas, kept, dispatch, trees, chains, inputs] =>
    match unhex? output, gas.toNat?, number? dispatch, number? trees,
      numbers? chains, parseInputs inputs with
    | some output, some gas, some dispatch, some trees, some chains,
        some inputs =>
      pure ⟨⟨status, output, gas, inputs⟩, kept = "1", dispatch, trees,
        chains⟩
    | _, _, _, _, _, _ => failWith s!"the oracle answered {answer.take 200}"
  | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The gas of a frame is that of the model, stage by stage, on a call in
any encoding of any signature: 188 for one that reverts, and for one that
the verifier takes the most of the stage it stops at, less what its digest
and digits save.  No frame uses more than the bound, and none changes the
state or the substate. -/
def gasAsModel (oracle : Oracle) (selector : List UInt8) :
    Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let (change, encoding) ← forAll genCase
  pure do
    let (triple, _) ← materialize oracle key m change
    let calldata := encode selector triple encoding
    let stages ← callStages oracle calldata
    let gas := stages.result.gas
    ensure stages.kept "the frame changed the state or the substate"
    ensure (gas ≤ gasBound)
      s!"the frame uses {gas} gas, and the bound is {gasBound}"
    let held := decode selector calldata
    cover 20 "the call reverts" held.isNone
    match held with
    | none =>
      stages.result.status === "revert"
      gas === revertGas
      stages.dispatch === none
    | some held =>
      let (lean, calls) := runLogged (verify held.pk held.m held.sig)
      let model := gasModel held (← hashInputs calls)
      cover 5 "accepted" lean
      for layer in List.range LAYERS.length do
        classify s!"refused at the digit sum of layer {layer}"
          (model.refusedAt == some layer)
      classify "refused at the root alone"
        (!lean && model.refusedAt.isNone)
      cover 1 "a one-time key with no digit 0: its chains use the most"
        (model.chains.any (· ≥ chainsGas))
      classify "within 250 gas of the bound" (gas + 250 ≥ gasBound)
      stages.result.status === "ok"
      stages.dispatch === some dispatchGas
      stages.trees === some model.trees
      stages.chains === model.chains
      gas === model.frame

/-- A frame with some gas: its answer, the gas it used, and whether it left
the state and the substate as they were.  A halt is named. -/
def callWithGas (oracle : Oracle) (calldata : List UInt8) (gas : Nat) :
    TestT IO (Result × Bool) := do
  let answer ← oracle.ask ["callgas", hex calldata, toString gas]
  match answer.splitOn "\t" with
  | [status, output, used, kept] =>
    match unhex? output, used.toNat? with
    | some output, some used =>
      pure (⟨status, output, used, []⟩, kept = "1")
    | _, _ => failWith s!"the oracle answered {answer.take 200}"
  | _ => failWith s!"the oracle answered {answer.take 200}"

/-- A call answers on exactly the gas that its frame uses, and the same on
any more; on any less the frame runs out of gas, with no output and nothing
changed.  The answer of a call is then not a matter of the gas it is sent
with, once that is what it uses. -/
def runsOnItsGas (oracle : Oracle) (selector : List UInt8) :
    Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let (change, encoding) ← forAll genCase
  let more ← forAll (Gen.frequency [(1, pure 1),
    (2, Gen.nat (.constant 2 300)), (2, genNatBits 24)])
  let less ← forAll (genNatBits 17)
  pure do
    let (triple, _) ← materialize oracle key m change
    let calldata := encode selector triple encoding
    let whole ← callVerifier oracle calldata
    let used := whole.gas
    cover 15 "the call is answered" (whole.status == "ok")
    cover 15 "the call reverts" (whole.status == "revert")
    for gas in [used, used + more] do
      let (result, kept) ← callWithGas oracle calldata gas
      ensure (result.status == whole.status && result.output == whole.output)
        s!"with {gas} gas the verifier gives {showAnswer result}, and \
          with a block's {showAnswer whole}"
      result.gas === used
      ensure kept s!"with {gas} gas the frame changed the state"
    for gas in [used - 1, used - 1 - less % used] do
      let (result, kept) ← callWithGas oracle calldata gas
      ensure (result.status == "halt:OutOfGasError" && result.output == [])
        s!"with {gas} gas, under the {used} of the call, the verifier \
          gives {showAnswer result}"
      result.gas === gas
      ensure kept s!"with {gas} gas the frame changed the state"

/-- The gas that the statement gives for the vectors of the Foundry test,
of the frame alone: the least and the most of those it accepts, of the one
signed under the target at the bottom layer, and of a call with a byte of
padding set. -/
def fixtureGas (oracle : Oracle) (selector : List UInt8) :
    Property IO := propertyM do
  pure do
    let counts ← oracle.ask ["counts"]
    let (accepted, refused) ←
      match (counts.splitOn "\t").map String.toNat? with
      | [some accepted, some refused] => pure (accepted, refused)
      | _ => failWith s!"the oracle answered {counts}"
    let mut gases : List Nat := []
    let mut below : List Nat := []
    let mut reverts : List Nat := []
    for (kind, count) in [("vector", accepted), ("rejected", refused)] do
      for i in List.range count do
        let answer ← oracle.ask [kind, toString i]
        match answer.splitOn "\t" with
        | [name, pk, m, sig] =>
          match unhex? pk, unhex? m, unhex? sig with
          | some pk, some m, some sig =>
            let calldata := encode selector ⟨pk, m, sig⟩ .canonical
            let result ← callVerifier oracle calldata
            if kind = "vector" then
              gases := result.gas :: gases
              -- A byte of each padding in turn, on each vector.
              let field := i % 3
              let dirty := encode selector ⟨pk, m, sig⟩ (.dirty field 0 1)
              reverts := (← callVerifier oracle dirty).gas :: reverts
            if name = "python_sum_below_layer0" then
              result.output === word 0
              below := result.gas :: below
          | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
        | _ => failWith s!"the oracle answered {answer.take 200}"
    annotate s!"the gas of the vectors that are accepted: {gases.reverse}"
    gases.min? === some 80638
    gases.max? === some 80716
    below === [23237]
    ensure (reverts.all (· == revertGas) && !reverts.isEmpty)
      s!"calls with a byte of padding set revert after {reverts.reverse}"

end EvmProperty
