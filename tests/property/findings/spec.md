# The specification and the Python signer: property tests

Drivers `Property/Spec.lean` and `Property/Hash.lean`; oracles `oracle/spec.py`, `oracle/hash.py`, `oracle/fips202.py`.

    cd tests/property
    lake exe hash-property 300
    lake exe spec-property 200

`formal/Scheme/Spec.lean` at `28e21de` is run over Keccak-f[1600]; `evm/sphincs.py` is run on the hashes of hashlib and pycryptodome.
The tests of `formal/` run the specification's verifier on signatures that the Python made, and parts of its key generation on one key; they do not run its signer.

## What was tested

| Driver | Properties | Cases | Result |
| --- | --- | --- | --- |
| `hash-property` | 11: Keccak-256, SHAKE256, Keccak-f[1600], the tables, the padding, the calls of the permutation | 300 | pass |
| `spec-property` | 25: every function of the specification against the function of `sphincs.py`, and the cost model | 200 | pass |

- Every function of the specification gave the bytes of the Python on every case, at lengths and numbers past the scheme's own.
- Four whole signatures of the specification's `sign`, at pruning heights 2 to 5, are the bytes of `sphincs.sign`.
- The calls of the permutation are those of `scripts/scheme.py`: key generation at heights 0 to 7, verification at 829 in 812 hashes, and a signature at `RND + tries * DIGEST + FORS_SIGN + LOWER_TREES + Σ ((c + 1) * ENCODING + WOTS_DERIVE + TARGET_SUM * STEP)` for the randomizers it tried and the three counters it took.
- The standard key and signature of `formal/Tests/Spec.lean`, and the parts of them it names, are what `sphincs.py` makes today.

No disagreement was found between the specification and the Python.

`hash-property` covers Keccak-256 and SHAKE256 at every length of message and of output, the lengths around a block drawn often; Keccak-f[1600] on any state; every round constant, rotation and lane index against the formulas of FIPS 202; the padding at any first byte below `0x80`; the calls of the permutation of each hash.

Each row of `spec-property` is one function of the specification, on generated arguments, against the function of the same name in `sphincs.py`:

| Property | Functions | Arguments beyond the scheme's own |
| --- | --- | --- |
| be, toNat, chunks | `be`, `toNat`, `chunks` | a number past its width |
| an address | `adrs` | each field past its width |
| the tweakable hash | `th` | any lengths, the ends of a block |
| the secrets of one read | `secrets` | any count, none |
| a tree, and the climb from each leaf | `merkle`, `climb`, `treeNode`, `forsNode` | heights 0 to 6 |
| the climb from any index | `climb` | an index past the tree |
| a chain | `chain` | any two steps |
| the digits | `digits` | any lengths |
| a one-time key | `wotsSecrets`, `wotsPk` | any address |
| the search of a counter | `wotsCounter` | any start, any number of attempts |
| a one-time signature | `wotsSign`, `wotsPkFromSig` | a bit flipped, a signature cut short |
| the one-time key from any bytes | `wotsPkFromSig` | a counter ground to 339, 340 or 341, fewer chain values |
| a FORS signature | `forsSign`, `forsPkFromSig` | one tree or two |
| the FORS key from any bytes | `forsPkFromSig` | any number of indices and of openings |
| the digest, the position | `digest`, `position` | any lengths |
| key generation | `keygen` | pruning heights 0 to 7, any seed |
| the search of a randomizer | `randomizer` | any start, across the wrap at `2^144` |
| the randomizer of a signature | the first lines of `sign` | a key that keeps `2^13` to `2^18` top leaves |
| one layer of a signature | `signLayer`, `verifyLayer` | |
| the verifier | `verify` | parts of other lengths, any bytes |
| a whole signature | `keygen`, `sign`, `verify` | pruning heights 2 to 5 |
| the known answers of `formal/Tests/Spec.lean` | | the standard key and signature, made again by `sphincs.py` |

- The calls of the permutation are counted in each, and held to `scripts/scheme.py`: `STEP`, `LEAF`, `FORS_SIGN`, `LOWER_TREES`, `keygen(b)`, `keygen_calls(b)`, `VERIFY`, `VERIFY_CALLS`.
- A whole signature of the specification takes about 80 seconds, nearly all of it the sixteen SHAKE256 reads of 18,432 bytes at 5 seconds each, so a run makes few: two at 100 cases.
- Key generation at the two profiles is not run: at `b = 10` it would take 40 seconds, at `b = 18` nearly three hours. Its cost at any height is the model's at heights 0 to 7, which is the same formula.

## Findings

### 1. No vector takes the first randomizer, and none is of the automated profile

- Where: `evm/gen.py`, the vectors; `formal/Tests/Spec.lean`, the known answers of the randomizer.
- `sign` tries `R0`, `R0 + 1`, … and takes the first whose top leaf is kept. For standard users that is one try in 256 on average, so a vector takes `R0` itself once in 256.
- None does. The standard vector of `formal/Tests/Spec.lean` takes `R0 + 52`, and says so: `toNat R = toNat R0 + 52`.
- A signer that starts at `R0 + 1` makes every vector of the repository, byte for byte.

      # In sign of evm/sphincs.py.  The second number was 0.
      R0, i = int.from_bytes(o[:N], "big"), 1
      $ python3 scripts/check.py --write    # Nothing is written: no generated file changes.
      $ (cd evm && forge test)
      36 tests passed, 0 failed

  `scripts/check.py` says with the change what it says without it.
  At `28e21de` that was `ok`; at `2996a48` it is that `formal/BUILT` is stale, as on `main`.

- For automated users every top leaf is kept, so `R0` is always the randomizer: that signer would differ from the specification's on every signature. No vector is of that profile.
- Here: `the randomizer of a signature of sphincs.py` fails on the first case.

      ✗ the randomizer of a signature of sphincs.py failed after 1 test and 70 shrinks.
          forAll 18
          === failed
            lhs: some [25, 6, 120, 156, 177, 209, 15, 46, 102, 182, 45, 114, 16, 31, 112, 48, 252, 235]
            rhs: some [25, 6, 120, 156, 177, 209, 15, 46, 102, 182, 45, 114, 16, 31, 112, 48, 252, 236]

- The property gives `sphincs.sign` a key made by hand, which keeps `2^b` top leaves for `b` from 13 to 18 and has no kept subtree; the search does not read it.
- Low in severity: such a signer still makes signatures that verify. It is a hole of the kind of issues #55 and #56.
- A test: a message whose `R0` lands in the kept leaves of the standard key, found in some 256 tries of the digest, as one more vector of `evm/gen.py` and one more `#guard` of `formal/Tests/Spec.lean`.

## Seeded faults

Each fault was put in alone, the checks run, and the fault taken out.

### In `evm/sphincs.py`

"Upstream" is `scripts/check.py`, then `scripts/check.py --write` and `forge test`.

| | Fault | Upstream | `spec-property` |
| --- | --- | --- | --- |
| P1 | the signer takes the second counter whose digits sum to the target | caught: an assertion of `evm/gen.py` | fails: a one-time signature; one layer of a signature; a whole signature |
| P2 | the secrets of a FORS tree are read at the address of tree `c`, not of its first leaf | stale vectors; written again, 36 tests pass | fails: a FORS signature; a whole signature |
| P3 | the secrets do not depend on the seed | stale vectors; written again, 36 tests pass | fails: the secrets of one read, and six more |
| P4 | the first randomizer does not depend on the secret `prf` | stale vectors; written again, 36 tests pass | fails: a whole signature |
| P5 | the surrogates are read at the address of the keys | stale vectors; written again, 36 tests pass | fails: key generation; one layer of a signature; a whole signature |
| P6 | the profile does not enter the key derivation | stale vectors; written again, 36 tests pass | fails: key generation; one layer of a signature; a whole signature |
| P7 | the search of a randomizer starts one after the first | passes, nothing is stale | fails: the randomizer of a signature of `sphincs.py` (finding 1) |

- For P2 to P6 `scripts/check.py` says that `evm/test/LeanSphincs.t.sol` is stale and to run `scripts/check.py --write`; after that and `evm/gen.py --measure` nothing fails. It says that the signer changed, not that it left the specification.
- With P3 every secret of a key is a function of its public parameter `P`.
- P7 passed a first run of `spec-property`: the search of the Python is inside its `sign`, and the property that compared the searches ran a copy of those lines in the oracle. The property of finding 1 was added for it.

### In `formal/Scheme/Spec.lean`

| | Fault | `spec-property` | `evm-property` |
| --- | --- | --- | --- |
| L1 | the secrets of a FORS tree are read at the address of tree `c` | fails: a FORS signature; a whole signature | passes |
| L2 | a surrogate is hashed one level lower | fails: key generation; a whole signature | passes |
| L3 | the secrets do not depend on the seed | fails: the secrets of one read, and six more | passes |
| L4 | the surrogates of the top path are in the other order | fails: a whole signature | passes |
| L5 | the first randomizer does not depend on the secret `prf` | fails: a whole signature | passes |
| L6 | a digit sum above the target is taken | fails: the one-time key read from any bytes | fails: the vectors; the verifier answers as the specification |
| L7 | the leaf of the bottom tree is 4 bits of the digest | fails: the digest; the search of a randomizer; the verifier | fails: the vectors; the verifier answers as the specification |
| L8 | every level of a climb reads the lowest bit of the index | fails: a FORS signature, and four more | fails: the vectors; the verifier answers as the specification |
| L9 | the signer starts its counters at 1 | fails: a one-time signature; a whole signature | passes |

- L1 to L5 and L9 are faults of the signer and of key generation, which the EVM driver does not run.
- L6 passed a first run of `spec-property` at 20 cases: a counter whose digits sum to more than the target is one in two hundred. `the one-time key read from any bytes` now grinds a counter to 339 and to 341 as well as to 340, and fails on the first case.
- L4 and L5 are seen only by a whole signature, which takes 80 seconds: a run of 100 cases makes two.

## What was not found upstream

The issues and pull requests of `ethereum/lean-sphincs` up to #71 were read on 2026-12-11.
Pull request #58 added a vector at a counter that is not the least; nothing there is about the randomizer.
