# The key derivation of the wallet: property tests

Driver `Property/Wallet.lean`; oracle `oracle/wallet.py`.

    cd tests/property
    lake exe wallet-property 300

`wallet/key-derivation.md` at `395169f` says how a wallet gets the 32-byte seed `S` of key generation from a BIP-39 recovery phrase: the seed `B` of BIP-39, the root of SLIP-0010 keyed with `leanSPHINCS seed`, and five hardened levels, `m/44'/1272979177'/account'/0'/index'`.
`wallet/key_derivation.py` is that derivation, and `--check` makes the test vectors of section 6 again and looks for each value in the document.

The oracle has the derivation a second time, written from BIP-39, "From mnemonic to seed", and from section 1 of the document: PBKDF2 of RFC 8018 written out over HMAC-SHA512 of the standard library, one block of 2,048 rounds, and the chain.
It takes the master key string and the path from the document, and shares no line with the wallet.

## What was tested

| Property | Against | Cases | Result |
| --- | --- | --- | --- |
| the master key string and the scheme number are the document's | the bytes and the number of sections 1 and 2; the CRC-32 of `leanSPHINCS`, bit by bit | 1 | pass |
| the seed of a phrase and a passphrase is that of BIP-39 | PBKDF2 on the phrase in NFKD, salted with `mnemonic` and the passphrase in NFKD; rule 5 | 100 | pass |
| the seed of a key is the chain of the document, node by node | `k` and `c` of the root and of each of the five levels, and `S`; rule 1 | 100 | pass |
| the keys next to one another have different seeds | nine keys of three accounts and three indices, and the first with its account and index exchanged | 100 | pass |
| the test vectors of the document are those of the chain | the 18 values of section 6, the public keys by `sphincs.keygen`; the path words, the number and the bytes of sections 1 and 2 | 1 | pass |

The rows are of a run of 100 cases on 2026-12-23, 6 s.

- A phrase has 24 words, or 0, 1, 12, 15, 18, 21, 23, 25 or 48, which rule 5 refuses. Its words are of the English, Spanish, French, Japanese, Korean and Chinese lists of BIP-39, the accented ones composed and decomposed, and one phrase in five is joined by ideographic spaces.
- A passphrase is none, `TREZOR`, or one to eight pieces: ASCII, an accent composed and decomposed, a ligature, a letter at full and at half width, the angstrom and the ohm signs, a fraction, a space that is not U+0020, marks in another order than the canonical one, a Korean syllable, a letter outside the basic plane.
- An account and an index are at 0 to 3, 43 to 45, `2^31 - 2` and `2^31 - 1`, anywhere below `2^31`, or at -1, around `2^31` and `2^32`, and at `2^64`, which rule 1 refuses. `B` is any 64 bytes.
- The code is asked for every node of a path, so a level out of place fails at that level, and not only at `S`.

The code gave the seed of BIP-39 on every phrase of 24 words and refused every other, and gave the nodes of the document's chain on every path that the document has and refused every other.
The 18 values of section 6 are those of the chain, and the public keys those of `sphincs.keygen` at the standard profile.

The document was read against what it cites, on 2026-12-23: BIP-39, SLIP-0010, BIP-32, BIP-44 and SLIP-0044.
Its `B` is that of BIP-39, its root and its step are SLIP-0010's for a key that is a byte string, with a master key string of its own, and 1272979177, `0x4BE01EE9`, is the CRC-32 of `leanSPHINCS`.
SLIP-0044 has no coin type of that number.
No disagreement was found between the document, the code and the two standards.

## Findings

### 1. The check of the wallet passes five wrong derivations

Finding 13 of the README. Found on 2026-12-23, at `395169f`; it stands there.
A hole of the check: `wallet/key_derivation.py` has none of these faults.

- Where: `self_checks` and `--check` of `wallet/key_derivation.py`; section 6 of `wallet/key-derivation.md`.
- The phrases and the passphrases of the test vectors and of the self-checks are ASCII, which NFKD leaves as it is. Their accounts and indices are 0 and 1. No check gives `seed` an index of `2^31`.
- Five wrong derivations pass `--check`, each one change of `wallet/key_derivation.py` in a clean export of `395169f`:

  | | Fault | `--check` | `wallet-property`, 100 cases |
  | --- | --- | --- | --- |
  | W1 | the passphrase is not put in NFKD | passes | fails: the seed of a phrase and a passphrase is that of BIP-39, at its 3rd case |
  | W2 | the phrase is not put in NFKD | passes | fails: the same, at its 1st case |
  | W3 | the fourth level of the path is the account, for an account of 2 or more | passes | fails: the seed of a key is the chain of the document, at its 3rd case |
  | W4 | an index of 2 or more is taken one less | passes | fails: the seed of a key is the chain of the document; the keys next to one another have different seeds; each at its 2nd case |
  | W5 | an index of `2^31` or more is taken modulo `2^31`, and not refused | passes | fails: the seed of a key is the chain of the document, at its 2nd case |

      # In bip39_seed of wallet/key_derivation.py.  The salt was put in NFKD.
      salt = ("mnemonic" + passphrase).encode("utf-8")
      $ python3 wallet/key_derivation.py --check
      ok: wallet/key-derivation.md holds the 18 values above

- With W1 a passphrase typed with a composed `é` and the same passphrase with a decomposed one are two keys, where BIP-39 has one: a phrase restored on another keyboard would give another key.
- With W4 the indices 1 and 2 of an account are one key: by rule 6 a wallet moves to the next index when a key reaches its limit of signatures, and would go on signing with the same key.
- No workflow, `scripts/check.py` or Makefile runs `--check`; the open pull request #152 puts it in the workflow, and binds each value to its label in the document. The five were not run against it, and it adds no vector.
- The open pull request #148 puts the phrase in NFKD before it counts the words, and adds self-checks of a phrase with U+00B4 and of the indices -1 and `2^31`, which are of the kind of W2 and of W5. The five were not run against it; nothing in it is of the kind of W1, W3 or W4.
- Low in severity, as the other holes of the checks are. A test: a vector in section 6 with a passphrase that NFKD changes, one of an account and an index of 2 or more, and a self-check that `seed` refuses an index of `2^31`.

## Seeded faults

Each fault was put alone in `wallet/key_derivation.py`, `--check` and the driver run, and the fault taken out.
W1 to W5 are in the table of finding 1.

| | Fault | `--check` | `wallet-property` |
| --- | --- | --- | --- |
| D1 | the document gives the second word of the path as `CBE01EE8` | passes | fails: the test vectors of the document are those of the chain |

- D1 is a fault of the document: `--check` looks for the values of section 6, and its self-check compares the path words of the code with a copy in the code.
- W4 passed a first version of `the keys next to one another have different seeds`, which drew two keys at random: it now takes the nine keys next to a drawn one.

## What was not found upstream

The issues and pull requests of `ethereum/lean-sphincs` were read by title up to #167 on 2026-12-23, and #148 and #152 in full.

- #148, open, is about a phrase with a trailing newline or more than one space between its words, which gives another `B`, and about a `k`, `c` or `B` of another length and an index that is not an integer. The generators here draw none of those: the words of a phrase are joined by one space or one ideographic space, no word has a character that NFKD turns into a space, and `B` is 64 bytes.
- #152, open, is about `--check` taking a value anywhere in the document.
- Nothing there is about a passphrase or a phrase that NFKD changes, or about a path of an account or an index above 1: finding 1.
