import Support
import Hedgehog

/-!
# The specification at the standard profile

`Property/Spec.lean` runs the key generation of the specification at pruning heights 0 to 7, and its signer at 2 to
5, for their time.

Here both run at `b = 10`, the standard profile: a key of 1,024 kept leaves and one signature of it, against
`evm/sphincs.py` and the cost model of `scripts/scheme.py`.

A case takes two minutes, so this driver is run on its own.

```
lake exe slow-property            # 1 case.
lake exe slow-property 3
```
-/

open Hedgehog Support

namespace SlowProperty

open leanSphincs leanSphincs.Spec

/-- A list of byte strings, joined by `,`; `.` is the empty list. -/
def hexList (items : List (List UInt8)) : String :=
  if items.isEmpty then "." else ",".intercalate (items.map hex)

/-- The levels of a tree, joined by `;`. -/
def levelsText (levels : List (List (List UInt8))) : String :=
  ";".intercalate (levels.map hexList)

/-- A key of the standard profile and a signature of it: the bytes of `sphincs.py`, at the cost of the model. -/
def standardProfile (oracle : Oracle) (model : String → Nat) : Property IO := propertyM do
  let S ← forAllWith hex (genBytesN 32)
  let m ← forAllWith hex (genBytesN MSG_LEN)
  pure do
    let b := Profile.standard.b
    let ((pk, sk), calls) := runLogged (keygen S b)
    match (← oracle.ask ["keygen", hex S, toString b]).splitOn "\t" with
    | [pythonPk, prf, kept, surrogates] =>
      hex pk === pythonPk
      hex sk.prf === prf
      ensure (levelsText sk.kept == kept) "the kept nodes are not those of sphincs.py"
      hexList sk.surrogates === surrogates
    | _ => failWith "the oracle gave no key"
    s!"{calls.count}\t{(paddedInputs calls).length}" === (← oracle.ask ["keygencost", toString b])
    calls.other === 0
    toString (sk.kept.flatten.flatten.length + sk.surrogates.flatten.length) ===
      (← oracle.ask ["statebytes", toString b])
    let (signature, calls) := runCounted (sign sk m)
    let some sig := signature | failWith "the specification signs nothing"
    sig === (← oracle.askBytes ["sign", hex S, toString b, hex m])
    run (verify pk m sig) === true
    -- The cost of the signature: the two searches, and what every signature costs.
    let first := toNat ((run (keccak256 (sk.prf ++ sk.P ++ FRAME ++ m))).take N)
    let tries := (toNat (sig.take N) + 2 ^ (8 * N) - first) % 2 ^ (8 * N) + 1
    let counters := (List.range 3).map fun layer => toNat ((sig.drop (layerStart layer)).take 4)
    annotate s!"{tries} randomizers, the counters {counters}"
    classify "the first randomizer is taken" (tries = 1)
    let searches := tries * model "DIGEST" + (counters.map fun c => (c + 1) * model "ENCODING").sum
    let fixed := model "RND" + model "FORS_SIGN" + model "LOWER_TREES" +
      3 * (model "WOTS_DERIVE" + model "TARGET_SUM" * model "STEP")
    calls.count === searches + fixed
    calls.other === 0

end SlowProperty

open SlowProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args 1
  let select ← Selection.fromEnv
  let oracle ← Oracle.start "spec"
  -- The numbers of scripts/scheme.py.
  let pairs := ((← oracle.askIO ["model"]).splitOn "\t").filterMap fun pair =>
    match pair.splitOn "=" with
    | [name, value] => value.toNat?.map (name, ·)
    | _ => none
  let names := ["DIGEST", "ENCODING", "RND", "FORS_SIGN", "LOWER_TREES", "WOTS_DERIVE", "TARGET_SUM", "STEP"]
  for name in names do
    if (pairs.lookup name).isNone then throw (IO.userError s!"scripts/scheme.py has no {name}")
  let model (name : String) : Nat := (pairs.lookup name).getD 0
  let ok ← checkGroup "slow" [
    ("a key and a signature of the standard profile are those of sphincs.py, at the cost of the model",
      ((standardProfile oracle model).withTests cases).withShrinks 0)] select
  pure (if ok then 0 else 1)
