import Support
import Hedgehog

/-!
# The specification against the Python signer

`formal/Scheme/Spec.lean` is the scheme, and `evm/sphincs.py` says it follows it definition by definition.

The tests of `formal/` run the verifier of the specification on signatures that the Python made.

They do not run its key generation or its signer, so nothing there holds the two signers to each other.

Here every function of the specification runs over Keccak-f[1600], and its answer is held to the function of the
same name in `sphincs.py`, which runs on the hashes of `hashlib` and pycryptodome (`oracle/spec.py`):

* the helpers, at and past the widths of their fields;
* the trees, the chains and the one-time signature, at any address;
* the FORS signature, with one tree or a few;
* key generation, at any pruning height that is cheap enough to run;
* the two searches of the signer, from any start;
* one layer of a signature, and a whole signature.

The calls of the permutation are counted and held to `scripts/scheme.py`, the cost model.

```
lake exe spec-property            # 100 cases of the cheap properties, fewer of the dear ones.
lake exe spec-property 1000
```
-/

open Hedgehog Support

namespace SpecProperty

open leanSphincs leanSphincs.Spec

/-! ### Text forms, the oracle's -/

/-- A list of byte strings, joined by `,`; `.` is the empty list. -/
def hexList (items : List (List UInt8)) : String :=
  if items.isEmpty then "." else ",".intercalate (items.map hex)

/-- A list of numbers, joined by `,`; `.` is the empty list. -/
def nats (values : List Nat) : String :=
  if values.isEmpty then "." else ",".intercalate (values.map toString)

/-- The levels of a tree, joined by `;`. -/
def levelsText (levels : List (List (List UInt8))) : String :=
  ";".intercalate (levels.map hexList)

/-- Two texts are the same; a long one is cut in the report. -/
def sameText (name lean python : String) : TestT IO Unit :=
  ensure (lean == python)
    s!"{name}: the specification gives {lean.take 300}, sphincs.py {python.take 300}"

/-! ### Generators -/

/-- A hash value. -/
def genHash : Gen (List UInt8) := genBytesN N

/-- The public parameter: 18 bytes, or any, since the hashes take any. -/
def genP : Gen (List UInt8) := Gen.frequency [(5, genBytesN N), (1, genBytes (.linear 0 40))]

/-- A seed: 32 bytes of one value, any 32 bytes, or any bytes. -/
def genSeed : Gen (List UInt8) :=
  Gen.frequency [
    (4, (List.replicate 32 ·) <$> Gen.integral (.constant 0 3)),
    (2, genBytesN 32),
    (1, genBytes (.linear 0 64))]

/-- A message: one of a few, or any 36 bytes. -/
def genMessage : Gen (List UInt8) :=
  Gen.frequency [
    (3, (fun (i : UInt8) => (List.range MSG_LEN).map fun j => i + 7 * j.toUInt8) <$> Gen.integral (.constant 0 7)),
    (1, genBytesN MSG_LEN)]

def genLayer : Gen Nat := Gen.nat (.constant 0 2)

/-- A tree index: the 8 bytes of its field. -/
def genTree : Gen Nat := genNatBits 64

/-- A leaf, a chain or a step: the 4 bytes of its field. -/
def genWord : Gen Nat := genNatBits 32

/-- The hash of the two children of a node: of a tree of the hypertree, or of a FORS tree. -/
inductive Node where
  | ofTree (P : List UInt8) (layer index : Nat)
  | ofFors (P : List UInt8) (index leaf c : Nat)

def Node.run : Node → Nat → Nat → Bytes → Perm Bytes
  | .ofTree P layer index => treeNode P layer index
  | .ofFors P index leaf c => forsNode P index leaf c

def Node.text : Node → String
  | .ofTree P layer index => s!"tree:{hex P}:{layer}:{index}"
  | .ofFors P index leaf c => s!"fors:{hex P}:{index}:{leaf}:{c}"

def genNode : Gen Node :=
  Gen.choice [
    .ofTree <$> genP <*> genLayer <*> genTree,
    .ofFors <$> genP <*> genTree <*> genWord <*> Gen.nat (.constant 0 (K - 1))]

/-! ### The helpers -/

/-- `be` writes the number modulo `256 ^ width`, and `toNat` reads it back. -/
def bigEndian (oracle : Oracle) : Property IO := propertyM do
  let width ← forAll (Gen.nat (.linear 0 40))
  let x ← forAll (genNatBits (8 * width + 8))
  pure do
    let bytes := be width x
    classify "the number does not fit" (x ≥ 256 ^ width)
    bytes.length === width
    toNat bytes === x % 256 ^ width
    hex bytes === (← oracle.ask ["be", toString width, toString (x % 256 ^ width)])

/-- `toNat` reads any bytes, and `be` writes them back. -/
def readsBack : Property IO := propertyM do
  let bytes ← forAllWith hex (genBytes (.linear 0 40))
  pure do
    be bytes.length (toNat bytes) === bytes
    ensure (toNat bytes < 256 ^ bytes.length) "the number is past its bytes"

def chunked (oracle : Oracle) : Property IO := propertyM do
  let x ← forAllWith hex (genBytes (.linear 0 120))
  let size ← forAll (Gen.nat (.linear 1 40))
  pure do
    classify "the last chunk is short" (x.length % size ≠ 0)
    hexList (chunks x size) === (← oracle.ask ["chunks", hex x, toString size])

/-- A field of an address: within its bytes, or sometimes past them. -/
def genField (bytes : Nat) : Gen Nat :=
  Gen.frequency [(9, genNatBits (8 * bytes)), (1, (· + 2 ^ (8 * bytes)) <$> genNatBits (8 * bytes))]

/-- An address is its six fields, big-endian; a field past its width is taken modulo the width. -/
def address (oracle : Oracle) : Property IO := propertyM do
  let layer ← forAll (genField 1)
  let tree ← forAll (genField 8)
  let typ ← forAll (genField 1)
  let keypair ← forAll (genField 4)
  let word2 ← forAll (genField 4)
  let word3 ← forAll (genField 4)
  pure do
    let fits := layer < 2 ^ 8 && tree < 2 ^ 64 && typ < 2 ^ 8 && keypair < 2 ^ 32 && word2 < 2 ^ 32 && word3 < 2 ^ 32
    cover 20 "a field is past its width" (!fits)
    let reduced := [layer % 2 ^ 8, tree % 2 ^ 64, typ % 2 ^ 8, keypair % 2 ^ 32, word2 % 2 ^ 32, word3 % 2 ^ 32]
    let bytes := adrs layer tree typ keypair word2 word3
    bytes.length === 22
    hex bytes === (← oracle.ask ("adrs" :: reduced.map toString))

/-- The length of what a tweakable hash is given: any, and the ends of a block for an 18-byte `P`. -/
def genPayload : Gen (List UInt8) :=
  genBytes =<< Gen.choice [
    pure (.linear 0 300),
    Range.singleton <$> Gen.element [0, N, 2 * N, 95, 96, 97, 231, 232, 233, K * N, V * N]]

def tweakableHash (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let address ← forAllWith hex (Gen.frequency [(5, genBytesN 22), (1, genBytes (.linear 0 40))])
  let x ← forAllWith hex genPayload
  pure do
    let length := P.length + address.length + x.length
    cover 5 "the input ends on a block or one byte short" (length % 136 = 0 || length % 136 = 135)
    cover 20 "the input is longer than a block" (length > 136)
    let (value, calls) := runCounted (th P address x)
    hex value === (← oracle.ask ["th", hex P, hex address, hex x])
    calls.count === length / 136 + 1

/-- The secrets of one SHAKE256 read: any count, and sometimes the 1,024 of a FORS tree. -/
def secretsOf (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let S ← forAllWith hex genSeed
  let address ← forAllWith hex (genBytesN 22)
  let count ← forAll (Gen.frequency [(12, Gen.nat (.linear 0 80)), (1, pure V), (1, pure (2 ^ A))])
  pure do
    cover 1 "nothing is read" (count = 0)
    cover 15 "more than a block is read" (count * N > 136)
    classify "the secrets of a FORS tree" (count = 2 ^ A)
    let (values, calls) := runCounted (secrets P S count address)
    values.length === count
    sameText "the secrets" (hexList values) (← oracle.ask ["secrets", hex P, hex S, toString count, hex address])
    calls.count === (P.length + 22 + S.length) / 136 + 1 + (count * N - 1) / 136

/-! ### Trees -/

def tree (oracle : Oracle) : Property IO := propertyM do
  let node ← forAllWith Node.text genNode
  let height ← forAll (Gen.nat (.linear 0 6))
  let leaves ← forAllWith hexList (Gen.list (.singleton (2 ^ height)) genHash)
  let leaf ← forAll (Gen.nat (.constant 0 (2 ^ height - 1)))
  pure do
    cover 5 "the tree is one leaf" (height = 0)
    let levels := run (merkle node.run height leaves)
    levels.length === height + 1
    sameText "the levels" (levelsText levels) (← oracle.ask ["merkle", node.text, hexList leaves])
    -- The siblings of a leaf, as the signer reads them, lead `climb` to the root.
    let path := (List.range height).map fun z => (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    let root := (levels.getD height []).getD 0 []
    run (climb node.run (leaves.getD leaf []) leaf path) === root

/-- `climb` from any value at any index, the index past the tree or not. -/
def climbs (oracle : Oracle) : Property IO := propertyM do
  let node ← forAllWith Node.text genNode
  let value ← forAllWith hex genHash
  let path ← forAllWith hexList (Gen.list (.linear 0 10) genHash)
  let index ← forAll (Gen.choice [genNatBits 24, Gen.nat (.constant 0 (2 ^ path.length - 1))])
  pure do
    cover 5 "there is no sibling" path.isEmpty
    cover 20 "the index is past the tree" (index ≥ 2 ^ path.length)
    cover 20 "the index is in the tree" (index < 2 ^ path.length)
    hex (run (climb node.run value index path)) ===
      (← oracle.ask ["climb", node.text, hex value, toString index, hexList path])

/-! ### WOTS+C -/

/-- A one-time key: its place, and what it signs. -/
structure Place where
  P : List UInt8
  S : List UInt8
  layer : Nat
  tree : Nat
  leaf : Nat
  M : List UInt8

def Place.text (p : Place) : String :=
  s!"P {hex p.P}, S {hex p.S}, layer {p.layer}, tree {p.tree}, leaf {p.leaf}, M {hex p.M}"

def Place.words (p : Place) : List String := [hex p.P, toString p.layer, toString p.tree, toString p.leaf]

def Place.secretWords (p : Place) : List String :=
  [hex p.P, hex p.S, toString p.layer, toString p.tree, toString p.leaf]

def genPlace : Gen Place :=
  Place.mk <$> genP <*> genSeed <*> genLayer <*> genTree <*> genWord <*> genHash

def chained (oracle : Oracle) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  let i ← forAll genWord
  let value ← forAllWith hex genHash
  let (start, stop) ← forAll (Gen.frequency [
    (1, pure (0, W - 1)),
    (1, (0, ·) <$> Gen.nat (.constant 0 (W - 1))),
    (1, (·, W - 1) <$> Gen.nat (.constant 0 (W - 1))),
    (3, Prod.mk <$> Gen.nat (.constant 0 (W + 2)) <*> Gen.nat (.constant 0 (W + 2)))])
  let middle ← forAll (Gen.nat (.constant 0 (W + 2)))
  pure do
    cover 10 "there is no step" (stop ≤ start)
    cover 3 "the whole chain" (start = 0 && stop = W - 1)
    let (end_, calls) := runCounted (chain p.P p.layer p.tree p.leaf i value start stop)
    hex end_ === (← oracle.ask (["chain"] ++ p.words ++ [toString i, hex value, toString start, toString stop]))
    calls.count === (stop - start) * ((p.P.length + 22 + N) / 136 + 1)
    -- A chain walked in two parts is the chain.
    if start ≤ middle && middle ≤ stop then
      let half := run (chain p.P p.layer p.tree p.leaf i value start middle)
      run (chain p.P p.layer p.tree p.leaf i half middle stop) === end_

def encoded (oracle : Oracle) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  let M ← forAllWith hex (Gen.frequency [(4, genHash), (1, genBytes (.linear 0 40))])
  let counter ← forAllWith hex (Gen.frequency [(4, genBytesN 4), (1, genBytes (.linear 0 8))])
  pure do
    let x := run (digits p.P p.layer p.tree p.leaf M counter)
    x.length === V
    ensure (x.all (· < W)) "a digit is past the chain"
    nats x === (← oracle.ask (["digits"] ++ p.words ++ [hex M, hex counter]))

def oneTimeKey (oracle : Oracle) (leafCost : Nat) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  pure do
    sameText "the chain starts" (hexList (run (wotsSecrets p.P p.S p.layer p.tree p.leaf)))
      (← oracle.ask ("wotssecrets" :: p.secretWords))
    let (pk, calls) := runCounted (wotsPk p.P p.S p.layer p.tree p.leaf)
    hex pk === (← oracle.ask ("wotspk" :: p.secretWords))
    if p.P.length = N && p.S.length = 32 then calls.count === leafCost

/-- The search of a counter, from any start, with any number of attempts. -/
def counterSearch (oracle : Oracle) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  let attempts ← forAll (Gen.frequency [(1, Gen.nat (.constant 0 3)), (4, Gen.nat (.linear 0 4000))])
  let start ← forAll (Gen.choice [pure 0, Gen.nat (.exponential 0 (2 ^ 32 - 4001)),
    (2 ^ 32 - 4001 - ·) <$> Gen.nat (.exponential 0 1000)])
  pure do
    let (found, calls) := runCounted (wotsCounter p.P p.layer p.tree p.leaf p.M attempts start)
    cover 15 "a counter is found" found.isSome
    cover 15 "no counter is found" found.isNone
    classify "the search starts at 0" (start = 0)
    let python ← oracle.ask (["counter"] ++ p.words ++ [hex p.M, toString attempts, toString start])
    match found with
    | none =>
      python === "none"
      calls.count === attempts
    | some (c, x) =>
      toString c === python
      x.sum === T
      x === run (digits p.P p.layer p.tree p.leaf p.M (be 4 c))
      calls.count === c - start + 1

/-- A one-time signature, and the key that the verifier reads from it. -/
def oneTimeSignature (oracle : Oracle) (step derive encoding : Nat) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  let position ← forAll (Gen.frequency [(1, Gen.nat (.constant 0 3)), (3, Gen.nat (.constant 4 (4 + V * N - 1)))])
  let bit ← forAll (Gen.nat (.constant 0 7))
  let cut ← forAll (Gen.nat (.linear 0 (4 + V * N)))
  pure do
    let (signature, calls) := runCounted (wotsSign p.P p.S p.layer p.tree p.leaf p.M)
    let some sig := signature | failWith "the specification gave no signature"
    sig.length === 4 + V * N
    sameText "the signature" (hex sig) (← oracle.ask (["wotssign"] ++ p.secretWords ++ [hex p.M]))
    if p.P.length = N && p.S.length = 32 then
      calls.count === (toNat (sig.take 4) + 1) * encoding + derive + T * step
    -- The verifier reaches the key, and from a changed signature what the Python reaches.
    let pk := run (wotsPk p.P p.S p.layer p.tree p.leaf)
    run (wotsPkFromSig p.P p.layer p.tree p.leaf p.M sig) === some pk
    let text (value : Option (List UInt8)) : String := match value with
      | some bytes => hex bytes
      | none => "none"
    let flipped := sig.modify position (· ^^^ (1 <<< bit.toUInt8))
    let fromFlipped := run (wotsPkFromSig p.P p.layer p.tree p.leaf p.M flipped)
    cover 10 "the counter changed, and there is no key" (position < 4 && fromFlipped.isNone)
    cover 30 "a chain value changed, and the key is another" (position ≥ 4 && fromFlipped.isSome)
    ensure (fromFlipped != some pk) "a changed signature reaches the key"
    text fromFlipped === (← oracle.ask (["wotspkfromsig"] ++ p.words ++ [hex p.M, hex flipped]))
    let short := sig.take cut
    text (run (wotsPkFromSig p.P p.layer p.tree p.leaf p.M short)) ===
      (← oracle.ask (["wotspkfromsig"] ++ p.words ++ [hex p.M, hex short]))

/-- The key that the verifier reads from any bytes: their counter is any, or one ground to a digit sum, the
target or a sum next to it.  A sum above the target is one counter in two hundred, so it is ground too. -/
def oneTimeKeyFromAnyBytes (oracle : Oracle) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  let ground ← forAll (Gen.frequency [(2, pure none), (4, pure (some T)), (1, pure (some (T - 1))),
    (2, pure (some (T + 1)))])
  let counter ← forAllWith hex (genBytesN 4)
  let values ← forAllWith hex (Gen.choice [genBytesN (V * N), genBytes (.linear 0 (V * N))])
  pure do
    let counter ← match ground with
      | some total => do
        let found ← oracle.ask (["counterofsum"] ++ p.words ++ [hex p.M, toString total, "40000"])
        match found.toNat? with
        | some c => pure (be 4 c)
        | none => pure counter
      | none => pure counter
    let sig := counter ++ values
    let sum := (run (digits p.P p.layer p.tree p.leaf p.M counter)).sum
    cover 8 "the digits sum to one more than the target" (sum = T + 1)
    cover 4 "the digits sum to one less than the target" (sum + 1 = T)
    let reached := run (wotsPkFromSig p.P p.layer p.tree p.leaf p.M sig)
    reached.isSome === (sum == T)
    cover 30 "the digits sum to the target" reached.isSome
    cover 10 "there are fewer chain values than chains" (reached.isSome && values.length < V * N)
    let text := match reached with
      | some bytes => hex bytes
      | none => "none"
    text === (← oracle.ask (["wotspkfromsig"] ++ p.words ++ [hex p.M, hex sig]))

/-! ### FORS -/

/-- A FORS signature of one tree or a few, and the key that the verifier reads from it. -/
def forsSignature (oracle : Oracle) (treeCost : Nat) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let S ← forAllWith hex genSeed
  let tree ← forAll genTree
  let leaf ← forAll genWord
  let indices ← forAll (Gen.list (.constant 1 2) (Gen.choice [Gen.nat (.constant 0 (2 ^ A - 1)),
    Gen.element [0, 1, 2 ^ A - 2, 2 ^ A - 1]]))
  let position ← forAll (Gen.nat (.constant 0 ((A + 1) * N - 1)))
  pure do
    let ((key, sig), calls) := runCounted (forsSign P S tree leaf indices)
    sig.length === indices.length * (A + 1) * N
    let python ← oracle.ask ["forssign", hex P, hex S, toString tree, toString leaf, nats indices]
    sameText "the key and the signature" (hex key ++ "\t" ++ hex sig) python
    if P.length = N && S.length = 32 then
      calls.count === indices.length * treeCost + (N + 22 + indices.length * N) / 136 + 1
    run (forsPkFromSig P tree leaf indices sig) === key
    let flipped := sig.modify position (· ^^^ 1)
    let fromFlipped := run (forsPkFromSig P tree leaf indices flipped)
    ensure (fromFlipped != key) "a changed signature reaches the key"
    let asked ← oracle.ask ["forspkfromsig", hex P, toString tree, toString leaf, nats indices, hex flipped]
    hex fromFlipped === asked

/-- The FORS key that the verifier reads from any bytes, with any number of indices. -/
def forsKeyFromAnyBytes (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let tree ← forAll genTree
  let leaf ← forAll genWord
  let indices ← forAll (Gen.list (.linear 0 K) (Gen.nat (.constant 0 (2 ^ A - 1))))
  let openings ← forAll (Gen.nat (.linear 0 K))
  let tail ← forAll (Gen.frequency [(1, pure 0), (1, Gen.nat (.constant 1 ((A + 1) * N - 1)))])
  let sig ← forAllWith hex (genBytesN (openings * (A + 1) * N + tail))
  pure do
    cover 10 "there are more openings than indices" (openings > indices.length)
    cover 10 "there are fewer openings than indices" (openings < indices.length)
    cover 20 "the last opening is short" (tail > 0)
    cover 20 "every opening is whole" (tail = 0)
    hex (run (forsPkFromSig P tree leaf indices sig)) ===
      (← oracle.ask ["forspkfromsig", hex P, toString tree, toString leaf, nats indices, hex sig])

/-! ### The digest -/

def digested (oracle : Oracle) : Property IO := propertyM do
  let R ← forAllWith hex (Gen.frequency [(4, genHash), (1, genBytes (.linear 0 40))])
  let P ← forAllWith hex genP
  let root ← forAllWith hex (Gen.frequency [(4, genHash), (1, genBytes (.linear 0 40))])
  let m ← forAllWith hex (Gen.frequency [(4, genMessage), (1, genBytes (.linear 0 80))])
  pure do
    let (index, indices) := run (digest R P root m)
    ensure (index < 2 ^ 28) "the index is past the hypertree"
    indices.length === K
    ensure (indices.all (· < 2 ^ A)) "an index is past its FORS tree"
    s!"{index}\t{nats indices}" === (← oracle.ask ["digest", hex R, hex P, hex root, hex m])

def positioned (oracle : Oracle) : Property IO := propertyM do
  let index ← forAll (Gen.choice [genNatBits 28, genNatBits 40])
  let layer ← forAll genLayer
  pure do
    let (tree, leaf) := position index layer
    s!"{tree}\t{leaf}" === (← oracle.ask ["position", toString index, toString layer])
    if index < 2 ^ 28 && layer = 2 then tree === 0

/-! ### Key generation -/

/-- A pruning height that key generation is cheap enough at. -/
def genHeight : Gen Nat :=
  Gen.frequency [(6, Gen.nat (.constant 0 3)), (3, Gen.nat (.constant 4 5)), (1, Gen.nat (.constant 6 7))]

/-- Key generation at any pruning height: the key, the kept nodes and the surrogates, and its cost. -/
def keyGeneration (oracle : Oracle) : Property IO := propertyM do
  let S ← forAllWith hex genSeed
  let b ← forAll genHeight
  pure do
    cover 5 "one leaf is kept" (b = 0)
    cover 2 "64 leaves or more are kept" (b ≥ 6)
    classify "the seed is not 32 bytes" (S.length ≠ 32)
    let ((pk, sk), calls) := runLogged (keygen S b)
    pk === sk.P ++ sk.root
    pk.length === 2 * N
    sk.S === S
    sk.b === b
    sk.prf.length === 32
    sk.surrogates.length === 18 - b
    sk.kept.length === b + 1
    let python ← oracle.ask ["keygen", hex S, toString b]
    match python.splitOn "\t" with
    | [pythonPk, prf, kept, surrogates] =>
      hex pk === pythonPk
      hex sk.prf === prf
      sameText "the kept nodes" (levelsText sk.kept) kept
      hexList sk.surrogates === surrogates
    | _ => failWith s!"the oracle answered {python.take 200}"
    -- The root is the kept root under the surrogates, as a verifier climbs from the first leaf.
    let keptRoot := (sk.kept.getD b []).getD 0 []
    let path := (List.range b).map fun z => (sk.kept.getD z []).getD 1 []
    let first := (sk.kept.getD 0 []).getD 0 []
    run (climb (treeNode sk.P 2 0) first 0 (path ++ sk.surrogates)) === sk.root
    run (climb (treeNode sk.P 2 0) first 0 path) === keptRoot
    if S.length = 32 then
      let cost ← oracle.ask ["keygencost", toString b]
      s!"{calls.count}\t{(paddedInputs calls).length}" === cost

/-! ### The signer -/

/-- The search of a randomizer, from any start, across the wrap at `2^144`. -/
def randomizerSearch (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genHash
  let root ← forAllWith hex genHash
  let b ← forAll (Gen.frequency [(1, pure 18), (1, Gen.nat (.constant 0 9)), (4, Gen.nat (.constant 10 17))])
  let m ← forAllWith hex genMessage
  let attempts ← forAll (Gen.frequency [(1, Gen.nat (.constant 0 3)), (4, Gen.nat (.linear 0 300))])
  let start ← forAll (Gen.frequency [
    (3, (2 ^ (8 * N) - ·) <$> Gen.nat (.constant 0 4)),
    (2, genNatBits (8 * N)),
    (1, (2 ^ (8 * N) + ·) <$> genNatBits 16)])
  pure do
    let sk : SecretKey := ⟨[], P, [], root, b, [], []⟩
    let (found, calls) := runCounted (randomizer sk m attempts start)
    cover 20 "a randomizer is found" found.isSome
    cover 10 "no randomizer is found" found.isNone
    let python ← oracle.ask ["randomizer", hex P, hex root, toString b, hex m, toString attempts, toString start]
    match found with
    | none =>
      python === "none"
      calls.count === attempts
    | some (R, index, indices) =>
      s!"{hex R}\t{index}\t{nats indices}" === python
      R.length === N
      ensure ((position index 2).2 < 2 ^ b) "the top leaf is not kept"
      (index, indices) === run (digest R P root m)
      let tries := (toNat R + 2 ^ (8 * N) - start % 2 ^ (8 * N)) % 2 ^ (8 * N) + 1
      calls.count === tries
      cover 3 "the search wraps" (toNat R < start % 2 ^ (8 * N))
      cover 5 "the first randomizer is taken" (tries = 1)

/-- The randomizer of a signature that `sphincs.py` makes is the one that the first lines of `sign` find.

The search of the Python is inside its `sign`, and a signature of the specification takes a minute, so the two
whole signers meet on few signatures, none of which takes the first randomizer.  Here the key keeps most of the
top leaves, and only the randomizer is compared. -/
def signedRandomizer (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genHash
  let prf ← forAllWith hex (genBytesN 32)
  let root ← forAllWith hex genHash
  let b ← forAll (Gen.frequency [(2, pure 18), (2, pure 17), (1, Gen.nat (.constant 13 16))])
  let m ← forAllWith hex genMessage
  pure do
    let sk : SecretKey := ⟨[], P, prf, root, b, [], []⟩
    let start := toNat ((run (keccak256 (prf ++ P ++ FRAME ++ m))).take N)
    let found := run (randomizer sk m ATTEMPTS start)
    let python ← oracle.askBytes ["signedrandomizer", hex P, hex prf, hex root, toString b, hex m]
    found.map (·.1) === some python
    cover 30 "the first randomizer is taken" (toNat python = start)
    cover 15 "a later randomizer is taken" (toNat python ≠ start)

/-- One layer of a signature: the one-time signature, the siblings, and the root that the layer above signs. -/
def layerSignature (oracle : Oracle) : Property IO := propertyM do
  let seed ← forAll (Gen.integral (.constant 0 3))
  let b ← forAll (Gen.nat (.constant 0 3))
  let layer ← forAll genLayer
  let low ← forAll (genNatBits 10)
  let top ← forAll (Gen.nat (.constant 0 (2 ^ b - 1)))
  let M ← forAllWith hex genHash
  pure do
    let S := List.replicate 32 seed
    let index := top * 2 ^ 10 + low
    let (_, sk) := run (keygen S b)
    let some (sig, root) := run (signLayer sk index layer M) | failWith "the specification gave no signature"
    let python ← oracle.ask ["signlayer", hex S, toString b, toString index, toString layer, hex M]
    sameText "the signature and the root" (hex sig ++ "\t" ++ hex root) python
    sig.length === 4 + V * N + LAYERS.getD layer 0 * N
    if layer = 2 then root === sk.root
    -- The verifier of the layer reaches the root.
    run (verifyLayer sk.P index layer M sig) === some root

/-- The known answers of `formal/Tests/Spec.lean` for the standard profile are what `sphincs.py` makes today.

The Foundry vectors are generated, and `scripts/check.py` says when they are stale; these are written in a Lean
source, and nothing else reads them again. -/
def leanVectors (oracle : Oracle) : Property IO := propertyM do
  pure do
    let answer ← oracle.ask ["leanvectors"]
    let names := (answer.splitOn "\t").map (·.splitOn "=")
    names.length === 7
    for pair in names do
      match pair with
      | [name, same] =>
        annotate s!"{name} of formal/Tests/Spec.lean"
        same === "1"
      | _ => failWith s!"the oracle answered {answer.take 200}"

/-- A whole signature: the bytes of the Python signer, a signature for the verifier, at the cost of the model. -/
def wholeSignature (oracle : Oracle) (model : String → Nat) : Property IO := propertyM do
  let seed ← forAll (Gen.integral (.constant 0 1))
  let b ← forAll (Gen.nat (.constant 2 5))
  let m ← forAllWith hex genMessage
  pure do
    let S := List.replicate 32 seed
    let (pk, sk) := run (keygen S b)
    let (signature, calls) := runCounted (sign sk m)
    let some sig := signature | failWith "the specification gave no signature"
    sig.length === SIG
    let python ← oracle.askBytes ["sign", hex S, toString b, hex m]
    for ((name, lean), (_, other)) in (partsOf sig).zip (partsOf python) do
      sameText name (hex lean) (hex other)
    sig === python
    run (verify pk m sig) === true
    -- The cost: the searches as they went, the rest as the model says.
    let first := toNat ((run (keccak256 (sk.prf ++ sk.P ++ FRAME ++ m))).take N)
    toString first === (← oracle.ask ["start", hex S, toString b, hex m])
    let tries := (toNat (sig.take N) + 2 ^ (8 * N) - first) % 2 ^ (8 * N) + 1
    let counters := (List.range 3).map fun layer => toNat ((sig.drop (layerStart layer)).take 4)
    annotate s!"{tries} randomizers, the counters {counters}"
    let searches := tries * model "DIGEST" + (counters.map fun c => (c + 1) * model "ENCODING").sum
    let fixed := model "RND" + model "FORS_SIGN" + model "LOWER_TREES" +
      3 * (model "WOTS_DERIVE" + model "TARGET_SUM" * model "STEP")
    calls.count === searches + fixed
    calls.other === 0

/-! ### The verifier -/

/-- What the verifier is given. -/
inductive Subject where
  /-- A signature of the Python signer. -/
  | signed
  /-- A signature with a part of another length. -/
  | lengths (pk m sig : Int)
  /-- Any bytes of the right lengths. -/
  | junk
  deriving Repr

def genSubject : Gen Subject := do
  let delta := Gen.element [(-1 : Int), 0, 0, 1]
  Gen.frequency [(3, pure .signed), (2, .lengths <$> delta <*> delta <*> delta), (1, pure .junk)]

/-- The verifier on signatures, on parts of other lengths and on any bytes: the answer of the Python, in no more
calls than the model says. -/
def verified (oracle : Oracle) (model : String → Nat) : Property IO := propertyM do
  let seed ← forAll (Gen.integral (.constant 0 3))
  let b ← forAll (Gen.nat (.constant 0 6))
  let m ← forAllWith hex genMessage
  let subject ← forAll genSubject
  let junk ← forAllWith (fun bytes => hex (bytes.take 40)) (genBytesN SIG)
  let more ← forAllWith hex (genBytesN 3)
  pure do
    let S := List.replicate 32 seed
    let python ← oracle.ask ["keygen", hex S, toString b]
    let some pk := (python.splitOn "\t").head?.bind unhex? | failWith s!"the oracle answered {python.take 200}"
    let signed ← oracle.askBytes ["sign", hex S, toString b, hex m]
    let resize (bytes : List UInt8) (delta : Int) (byte : UInt8) : List UInt8 :=
      if delta < 0 then bytes.dropLast else if delta > 0 then bytes ++ [byte] else bytes
    let (pk, m, sig) := match subject with
      | .signed => (pk, m, signed)
      | .lengths dpk dm dsig =>
        (resize pk dpk (more.getD 0 0), resize m dm (more.getD 1 0), resize signed dsig (more.getD 2 0))
      | .junk => (pk, m, junk)
    let (accepted, calls) := runLogged (verify pk m sig)
    let rightLengths := pk.length = 2 * N && m.length = MSG_LEN && sig.length = SIG
    cover 25 "accepted" accepted
    cover 10 "a part has another length" (!rightLengths)
    toString accepted === (← oracle.ask ["verify", hex pk, hex m, hex sig])
    ensure (calls.count ≤ model "VERIFY") s!"the verifier made {calls.count} calls"
    if !rightLengths then
      accepted === false
      calls.count === 0
    if accepted then
      calls.count === model "VERIFY"
      (paddedInputs calls).length === model "VERIFY_CALLS"
    match subject with
    | .signed => accepted === true
    | _ => pure ()

end SpecProperty

open SpecProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args
  let select ← Selection.fromEnv
  let oracle ← Oracle.start "spec"
  -- The numbers of scripts/scheme.py.
  let pairs := ((← oracle.askIO ["model"]).splitOn "\t").filterMap fun pair =>
    match pair.splitOn "=" with
    | [name, value] => value.toNat?.map (name, ·)
    | _ => none
  let names := ["STEP", "NODE", "WOTS_DERIVE", "FORS_TREE_DERIVE", "ENCODING", "DIGEST", "RND", "ROOTS", "LEAF",
    "FORS_SIGN", "LOWER_TREES", "TARGET_SUM", "VERIFY", "VERIFY_CALLS"]
  for name in names do
    if (pairs.lookup name).isNone then throw (IO.userError s!"scripts/scheme.py has no {name}")
  let model (name : String) : Nat := (pairs.lookup name).getD 0
  let treeCost := model "FORS_TREE_DERIVE" + 2 ^ leanSphincs.Spec.A * model "STEP" +
    (2 ^ leanSphincs.Spec.A - 1) * model "NODE"
  -- A slow property runs one test for every `n` cases.
  let fewOf (cases n : Nat) : Nat := max 2 (cases / n)
  let few (n : Nat) : Nat := fewOf cases n
  -- The number of cases from which a run is asked the share of each kind.  `withCoverFrom` counts the tests of
  -- its own property, so a slow one is asked from the tests it runs at that number of cases.
  let long := 200
  let ok ← checkGroup "spec" [
    ("be writes a number modulo its width", (bigEndian oracle).withTests cases),
    ("toNat reads back what be writes", readsBack.withTests cases),
    ("chunks", (chunked oracle).withTests cases),
    ("an address, its fields at and past their widths", ((address oracle).withTests cases).withCoverFrom long),
    ("the tweakable hash at every length", ((tweakableHash oracle).withTests cases).withCoverFrom long),
    ("the secrets of one SHAKE256 read", ((secretsOf oracle).withTests cases).withCoverFrom long),
    ("a tree of any height, and the climb from each leaf", ((tree oracle).withTests cases).withCoverFrom long),
    ("the climb from any index", ((climbs oracle).withTests cases).withCoverFrom long),
    ("a chain from any step to any step", ((chained oracle).withTests cases).withCoverFrom long),
    ("the digits of what a one-time key signs", (encoded oracle).withTests cases),
    ("a one-time key", (oneTimeKey oracle (model "LEAF")).withTests cases),
    ("the search of a counter", ((counterSearch oracle).withTests cases).withCoverFrom long),
    ("a one-time signature, and the key read back from it",
      ((oneTimeSignature oracle (model "STEP") (model "WOTS_DERIVE") (model "ENCODING")).withTests
        (few 2)).withCoverFrom (fewOf long 2)),
    ("the one-time key read from any bytes", ((oneTimeKeyFromAnyBytes oracle).withTests cases).withCoverFrom long),
    ("a FORS signature of one tree or two, and the key read back from it",
      ((forsSignature oracle treeCost).withTests (few 10)).withShrinks 4),
    ("the FORS key read from any bytes", ((forsKeyFromAnyBytes oracle).withTests cases).withCoverFrom long),
    ("the digest of a message", (digested oracle).withTests cases),
    ("the position of an index at a layer", (positioned oracle).withTests cases),
    ("key generation at any pruning height, and its cost",
      (((keyGeneration oracle).withTests (few 2)).withCoverFrom (fewOf long 2)).withShrinks 8),
    ("the search of a randomizer, across the wrap", ((randomizerSearch oracle).withTests cases).withCoverFrom long),
    ("the randomizer of a signature of sphincs.py", ((signedRandomizer oracle).withTests cases).withCoverFrom 50),
    ("one layer of a signature", ((layerSignature oracle).withTests (few 5)).withShrinks 4),
    ("the verifier, and its cost",
      (((verified oracle model).withTests (few 2)).withCoverFrom (fewOf long 2)).withShrinks 4),
    ("the known answers of formal/Tests/Spec.lean are those of sphincs.py", (leanVectors oracle).withTests 1),
    ("a whole signature is the Python signer's, at the cost of the model",
      ((wholeSignature oracle model).withTests (few 50)).withShrinks 0)] select
  pure (if ok then 0 else 1)
