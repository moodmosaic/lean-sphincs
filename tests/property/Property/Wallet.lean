import Support
import Hedgehog

/-!
# The key derivation of the wallet against its document

`wallet/key-derivation.md` says how a wallet obtains the 32-byte seed of key
generation from a BIP-39 recovery phrase: the seed of BIP-39, then a chain of
HMAC-SHA512 along a path of five hardened levels.  `wallet/key_derivation.py`
is that derivation, and checks itself on the vectors of the document.

Here the code is held to the document on generated inputs.  The oracle
(`oracle/wallet.py`) has the derivation a second time, written from BIP-39
and from section 1 of the document, over HMAC-SHA512 of the standard library:

* phrases of 24 words and of other lengths, of words that NFKD changes;
* passphrases with composed and decomposed characters, compatibility forms,
  marks in an order that NFKD changes, and characters outside the basic
  plane;
* accounts and indices at 0, at `2^31 - 1`, and at `2^31` and above, which
  the document refuses.

The test vectors of the document are made again by that chain, the public
keys by `evm/sphincs.py`, which `slow-property` holds to the specification at
the standard profile.

```
lake exe wallet-property          # 100 cases of each.
lake exe wallet-property 2000
```
-/

open Hedgehog Support

namespace WalletProperty

/-- The UTF-8 bytes of a text in hexadecimal, `-` for none: a text can hold
a tab, which separates the words of a line of the oracle. -/
def hexText (text : String) : String := hex text.toUTF8.toList

/-- A text for a report: as it is, and its bytes. -/
def showText (text : String) : String := s!"{text.quote} ({hexText text})"

/-- Words of the BIP-39 lists, and the same words written another way.

The English list is ASCII.  The Spanish and the French have accents, which a
keyboard gives composed and the lists hold decomposed.  The Japanese list has
kana with a voicing mark, and a Korean syllable is three letters after NFKD.
No word here has a character that NFKD turns into a space. -/
def vocabulary : List String :=
  ["abandon", "ability", "art", "legal", "winner", "zoo",
    -- Spanish, composed and decomposed.
    "\u00e1baco", "a\u0301baco", "c\u00f3digo", "ni\u00f1o", "nin\u0303o",
    -- French.
    "\u00e9chelle", "e\u0301chelle", "z\u00e8bre",
    -- Japanese: a voiced kana as one character, and as two.
    "\u304c\u3063\u3053\u3046", "\u304b\u3099\u3063\u3053\u3046",
    "\u3042\u3044\u3053\u304f\u3057\u3093",
    -- Korean, and Chinese.
    "\uac00\uaca9", "\u7684"]

/-- How many words a phrase has: 24, or a number that the document refuses. -/
def genWordCount : Gen Nat :=
  Gen.frequency [
    (8, pure 24),
    (2, Gen.element [0, 1, 12, 15, 18, 21, 23, 25, 48])]

/-- Pieces of a passphrase.  NFKD leaves the first ones as they are, and
changes the others: an accent composed, a ligature, a letter at full or half
width, a sign that is a letter, a fraction, a space that is not U+0020, marks
in another order than the canonical one, a Korean syllable, a letter of the
mathematical alphabets. -/
def pieces : List String :=
  ["a", "Z", "0", " ", "TREZOR", "e\u0301", "\u0301", "\u00df",
    String.singleton (Char.ofNat 0x1F600),
    "\u00e9", "\u00c5", "\u212b", "\u2126", "\ufb01", "\uff46", "\uff76\uff9e",
    "\u00b2", "\u00bd", "\u00a0", "\u3000", "\u0301\u0323", "\u1e9b\u0323",
    "\ud55c", String.singleton (Char.ofNat 0x1D49C)]

def genPassphrase : Gen String :=
  Gen.frequency [
    (2, pure ""),
    (1, pure "TREZOR"),
    (7, String.join <$> Gen.list (.linear 1 8) (Gen.element pieces))]

/-- The seed of a phrase and a passphrase is that of BIP-39: PBKDF2 with
HMAC-SHA512 and 2,048 rounds, on the phrase in NFKD, salted with `mnemonic`
and the passphrase in NFKD.  A phrase that has not 24 words is refused, by
rule 5 of the document.

The vectors of the document and the checks of the code are in ASCII: nothing
there tells a derivation that normalizes from one that does not. -/
def phraseSeed (oracle : Oracle) : Property IO := propertyM do
  let count ← forAll genWordCount
  let words ← forAllWith (fun words => showText (" ".intercalate words))
    (Gen.list (.singleton count) (Gen.element vocabulary))
  -- A Japanese sentence is joined by ideographic spaces, which NFKD makes
  -- spaces.
  let wide ← forAll (Gen.frequency [(4, pure false), (1, pure true)])
  let passphrase ← forAllWith showText genPassphrase
  pure do
    let phrase := (if wide then "\u3000" else " ").intercalate words
    let wallet ← oracle.ask ["seed", hexText phrase, hexText passphrase]
    let standard ← oracle.ask ["bip39", hexText phrase, hexText passphrase]
    match standard.splitOn "\t" with
    | [seed, counted, phraseChanged, passphraseChanged] =>
      counted === toString count
      cover 30 "a phrase of 24 words that NFKD changes"
        (count = 24 && phraseChanged = "1")
      cover 30 "a phrase of 24 words, and a passphrase that NFKD changes"
        (count = 24 && passphraseChanged = "1")
      cover 5 "a phrase of 24 words, and no passphrase"
        (count = 24 && passphrase.isEmpty)
      cover 5 "a phrase of another length" (count ≠ 24)
      classify "a phrase joined by ideographic spaces" (wide && count > 1)
      if count = 24 then wallet === seed else wallet === "refused"
    | _ => failWith s!"the oracle answered {standard.take 200}"

/-- An account or an index: at an edge of what the document takes, any
number below `2^31`, or one that it refuses. -/
def genLevel : Gen Int :=
  Gen.frequency [
    (4, Gen.element [0, 1, 2, 3, 43, 44, 45, 2 ^ 31 - 2, 2 ^ 31 - 1]),
    (4, Int.ofNat <$> genNatBits 31),
    (1, Gen.element [-1, 2 ^ 31, 2 ^ 31 + 1, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1,
      2 ^ 64])]

/-- The names of the nodes of a path, the root first. -/
def nodeNames : List String :=
  ["the root", "the level 44'", "the level of the scheme",
    "the level of the account", "the fixed level", "the level of the index"]

/-- The seed of a key is the chain of the document, node by node: the key
and the chain code of the root and of each of the five levels, and `S`.  An
account or an index that is not below `2^31` is refused, by rule 1.

The vectors of the document are of accounts and indices 0 and 1. -/
def keySeed (oracle : Oracle) : Property IO := propertyM do
  let B ← forAllWith hex (genBytesN 64)
  let account ← forAll genLevel
  let index ← forAll genLevel
  pure do
    let within (level : Int) : Bool := 0 ≤ level && level < 2 ^ 31
    cover 40 "a path of the document" (within account && within index)
    cover 15 "an account of 2 or more" (within account && account ≥ 2)
    cover 15 "an index of 2 or more" (within index && index ≥ 2)
    cover 2 "an account or an index of 2^31 - 1"
      (within account && within index &&
        (account = 2 ^ 31 - 1 || index = 2 ^ 31 - 1))
    cover 5 "an account or an index that the document refuses"
      (!(within account && within index))
    let words := [hex B, toString account, toString index]
    let wallet ← oracle.ask ("nodes" :: words)
    let document ← oracle.ask ("chain" :: words)
    (document == "refused") === !(within account && within index)
    match wallet.splitOn "\t", document.splitOn "\t" with
    | [nodes, seed], [chain, S] =>
      for ((name, node), other) in
          (nodeNames.zip (nodes.splitOn ",")).zip (chain.splitOn ",") do
        ensure (node == other)
          s!"{name} is {node} in the code, and {other} by the document"
      nodes === chain
      seed === S
    | _, _ => wallet === document

/-- The keys next to one another have different seeds: three accounts from
one that is drawn, three indices each, and the key whose account and index
are those of the first exchanged.

The chain of the oracle gives two paths two seeds, so the property before
this one says as much.  This one does not read that chain: it holds the code
to what a wallet needs of it, that the next index is another key. -/
def distinctSeeds (oracle : Oracle) : Property IO := propertyM do
  let B ← forAllWith hex (genBytesN 64)
  let low : Gen Nat := Gen.frequency [
    (3, Gen.nat (.constant 0 4)), (1, Gen.nat (.constant 0 (2 ^ 31 - 3)))]
  let account ← forAll low
  let index ← forAll low
  pure do
    cover 20 "the indices 1 and 2 are among them" (index ≤ 1)
    cover 20 "the accounts 1 and 2 are among them" (account ≤ 1)
    cover 10 "an account or an index above 4" (account > 4 || index > 4)
    let near := (List.range 3).flatMap fun i =>
      (List.range 3).map fun j => (account + i, index + j)
    let keys := if near.contains (index, account) then near
      else (index, account) :: near
    let mut seeds : List ((Nat × Nat) × String) := []
    for key in keys do
      let answer ← oracle.ask
        ["nodes", hex B, toString key.1, toString key.2]
      match answer.splitOn "\t" with
      | [_, seed] =>
        if let some (other, _) := seeds.find? (·.2 == seed) then
          failWith s!"the keys {other} and {key} have one seed, {seed}"
        seeds := (key, seed) :: seeds
      | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The answer of the oracle as pairs of a name and a value. -/
def pairsOf (answer : String) : List (String × String) :=
  (answer.splitOn "\t").filterMap fun pair =>
    match pair.splitOn "=" with
    | [name, value] => some (name, value)
    | _ => none

/-- The master key string and the scheme number of the code are those of
the document, and the number is the CRC-32 that the document says it is. -/
def constants (oracle : Oracle) : Property IO := propertyM do
  pure do
    let found := pairsOf (← oracle.ask ["constants"])
    found.length === 5
    found.lookup "label" === found.lookup "master"
    found.lookup "scheme" === found.lookup "number"
    found.lookup "crc32" === found.lookup "number"

/-- The test vectors of section 6 of the document, each value made again by
the chain of the oracle: the seeds of BIP-39, every node of the first vector,
the three `S`, and the public keys, by `sphincs.keygen`.  And what sections 1
and 2 say of the master key string, the scheme number and the path. -/
def documentVectors (oracle : Oracle) : Property IO := propertyM do
  pure do
    let found := pairsOf (← oracle.ask ["document"])
    found.length === 22
    let missing := (found.filter fun (_, held) => held ≠ "1").map (·.1)
    ensure missing.isEmpty
      s!"wallet/key-derivation.md has not the value of: {missing}"

end WalletProperty

open WalletProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args
  let select ← Selection.fromEnv
  let oracle ← Oracle.start "wallet"
  -- The number of cases from which a run is asked the share of each kind.
  let long := 300
  let ok ← checkGroup "wallet" [
    ("the master key string and the scheme number are the document's",
      (constants oracle).withTests 1),
    ("the seed of a phrase and a passphrase is that of BIP-39",
      ((phraseSeed oracle).withTests cases).withCoverFrom long),
    ("the seed of a key is the chain of the document, node by node",
      ((keySeed oracle).withTests cases).withCoverFrom long),
    ("the keys next to one another have different seeds",
      ((distinctSeeds oracle).withTests cases).withCoverFrom long),
    ("the test vectors of the document are those of the chain",
      (documentVectors oracle).withTests 1)] select
  pure (if ok then 0 else 1)
