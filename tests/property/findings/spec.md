# The specification and the Python signer: property tests

Drivers `Property/Spec.lean`, `Property/Hash.lean` and `Property/Slow.lean`; oracles `oracle/spec.py`, `oracle/hash.py`, `oracle/fips202.py`.

    cd tests/property
    lake exe hash-property 300
    lake exe spec-property 200
    lake exe slow-property

`formal/Scheme/Spec.lean` at `395169f` is run over Keccak-f[1600]; `evm/sphincs.py` at `395169f` is run on the hashes of hashlib and pycryptodome.
Since `27c690a`, where most of this record was written, the two changed in a line each: the last line of `Spec.verify` is `pure (decide (M = root))` since #133, and the docstring of `sphincs.py` no longer names `evm/gen.py`.
The tests of `formal/` run the specification's verifier on signatures that the Python made, and parts of its key generation on one key; they do not run its signer.

## What was tested

| Driver | Properties | Cases | Result |
| --- | --- | --- | --- |
| `hash-property` | 11: Keccak-256, SHAKE256, Keccak-f[1600], the tables, the padding, the calls of the permutation | 300 | pass |
| `spec-property` | 39: every function of the specification against the function of `sphincs.py`, the cost model, and the vectors of the Foundry test signed again | 100 | pass |
| `slow-property` | 2: a key of the standard profile and a signature of it; a whole signature of the automated profile | 1 | pass |

The rows of `spec-property` and `slow-property` are of a run on 2026-12-15, with the properties added since `e1b1142`; `hash-property` passed 100 cases in the same run.
On 2026-12-23, on `395169f`, the three passed again: `hash-property` and `spec-property` at 100 cases, `slow-property` at its one.
The 39th property of `spec-property` was added that day, for finding 7.
`e1b1142` is the commit `tests: update the suite for #90 and add edge properties` of this branch, as it was on `27c690a`.

- Every function of the specification gave the bytes of the Python on every case, at lengths and numbers past the scheme's own.
- Four whole signatures of the specification's `sign`, at pruning heights 2 to 5, are the bytes of `sphincs.sign`.
- The calls of the permutation are those of `scripts/scheme.py`: key generation at heights 0 to 7, verification at 920 in 900 hashes, and a signature at `RND + tries * DIGEST + FORS_SIGN + LOWER_TREES + Σ ((c + 1) * ENCODING + WOTS_DERIVE + TARGET_SUM * STEP)` for the randomizers it tried and the three counters it took.
- The standard key and signature of `formal/Tests/Spec.lean`, and the parts of them it names, are what `sphincs.py` makes today.
- A key of the specification at `b = 10`, its 2,047 kept nodes and 8 surrogates, and a signature of that key are the bytes of `sphincs.py`, at the calls of `scripts/scheme.py` (`slow-property`).
- A whole signature at `b = 20`, of a key whose top nodes are numbered, is the bytes of `sphincs.sign`, part by part (`slow-property`).

No disagreement was found between the specification and the Python on the bytes of a key or of a signature.
They differ on one input since pull request #80: a seed that is not 32 bytes makes a key in the specification, and `sphincs.keygen` refuses it.

`hash-property` covers Keccak-256 and SHAKE256 at every length of message and of output, the lengths around a block drawn often; SHAKE256 at the four reads of the scheme, of 52, 200, 800 and 20,480 bytes; Keccak-f[1600] on any state; every round constant, rotation and lane index against the formulas of FIPS 202; the padding at any first byte below `0x80`; the calls of the permutation of each hash.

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
| the search of a counter | `wotsCounter` | any start, any number of attempts; from 0, against the search of `sphincs.wots_sign` stopped at that number |
| a one-time key whose least counter is 0, 1 or 2 | `wotsCounter`, `wotsSign` | a value whose least counter is 0, 1 or 2, found by the oracle; the search stopped at that counter and at the one after |
| a one-time signature | `wotsSign`, `wotsPkFromSig` | a bit flipped, a signature cut short |
| the one-time key from any bytes | `wotsPkFromSig` | a counter ground to 374, 375 or 376, fewer chain values |
| a FORS signature | `forsSign`, `forsPkFromSig` | one tree or two |
| the FORS key from any bytes | `forsPkFromSig` | any number of indices and of openings |
| the digest, the position | `digest`, `position` | any lengths |
| key generation | `keygen` | pruning heights 0 to 7 |
| `sphincs.keygen` reads `b` | `keygen` | heights 0 to 7, each key made with either name of a profile set to `b` |
| the parameters | the constants | each constant that both define, one by one |
| the two profiles | `Profile.b`, `Profile.limit` | |
| the first read of key generation | the first line of `keygen` | `b = 10` and `b = 20`; any other `b`, which `sphincs.keygen` refuses |
| a seed of another length | the first line of `keygen` | 0 to 80 bytes: the specification reads it, `sphincs.keygen` refuses it |
| the search of a randomizer | `randomizer` | any start, across the wrap at `2^(8N)`, any number of attempts |
| the search of a randomizer at an edge | `randomizer` | a start whose top leaf is `2^b - 1` or `2^b`, found by the oracle, for `b` from 0 to 20 |
| the randomizer of a signature | the first lines of `sign` | a key that keeps `2^13` to `2^20` top leaves |
| the search inside `sphincs.sign` | `randomizer` | a first randomizer 1 to 4 below `2^(8N)` |
| the top path of a signature | the last lines of `signLayer` | `b = 10` and `b = 20`, a key whose nodes are numbered |
| the top layer of a signature | `signLayer` at layer 2 | `b = 10` and `b = 20`, a key whose top leaf is small, its nodes numbered |
| a message of another length | `sign` | 0 to 80 bytes |
| one layer of a signature | `signLayer`, `verifyLayer` | |
| the verifier | `verify` | parts a byte shorter or longer, any bytes, a layer signed at a digit sum of 339 or 341, the last bit of the top path flipped |
| a part of another length | `verify` | a key, a message or a signature that is empty, cut, or twice as long; several at once; the calls of Keccak-256 of `sphincs.verify` |
| a signature of a message of another length | `verify` | 0 to 80 bytes, with a signature that `sphincs.sign` makes when `MSG_LEN` is that length |
| a whole signature | `keygen`, `sign`, `verify` | pruning heights 2 to 5 |
| the known answers of `formal/Tests/Spec.lean` | | the standard key and signature, made again by `sphincs.py` |
| the vectors of the Foundry test | | the 37 vectors of `evm/test/LeanSphincs.t.sol`, signed again by `sphincs.py` from the seeds and the messages of `evm/gen.py` at `27c690a` |

- The calls of the permutation are counted in each, and held to `scripts/scheme.py`: `STEP`, `LEAF`, `FORS_SIGN`, `LOWER_TREES`, `keygen(b)`, `keygen_calls(b)`, `state_bytes(b)`, `VERIFY`, `VERIFY_CALLS`.
- A signature refused at the digit sum of a layer costs the specification the layers below and one hash more, no chain of that layer; one refused at the root costs `VERIFY`.
- A whole signature of the specification takes minutes, nearly all of it the seventeen SHAKE256 reads of 20,480 bytes, so a run makes few: two at 100 cases.
- Key generation at `b = 10` runs in `slow-property`; at `b = 20` it would take hours and is not run. Its cost at any height is the model's at heights 0 to 7, which is the same formula.
- What the two profiles have that the heights 0 to 7 do not is run without a key:
  - The first read of `keygen`, which gives `P` and `prf`, is its first call of the permutation: the specification is run to that call and no further.
  - `sphincs.keygen` is run as it stands, and stopped at its first one-time key. The keys of the other properties are made around its check that `b` is a profile.
  - `sphincs.sign` takes a key made by hand. Its search of a randomizer does not read the kept nodes, and its top path is read from them: a key whose nodes are numbered shows which it took.
- The two searches of the Python stop at `sphincs.ATTEMPTS`, which they read at the call. The oracle sets it for one call, so `sphincs.randomizer` and the search of `sphincs.wots_sign` are held to the specification at any number of attempts, the answer `None` included.

## Findings

### 1. No vector takes the first randomizer, and none is of the automated profile

Fixed upstream for the first randomizer; the half on the automated profile stands.
Reported as issue #89 on 2026-12-11. Pull request #94, merged on 2026-12-18 as `aa96d6b`, is a unit test of a signature that takes `R0`: at `395169f` the change below fails it, `test_sign_takes_first_randomizer`.
Issue #89 is open. No known answer is of an automated key, and P9 passes the checks of `395169f`; P11 and P12 fail the unit test of #120 that makes a key, signs and verifies under both names of a profile.
The rest of this section is as it was written at `e9adf0e`, where the four changes named here passed `scripts/check.py`.

- Where: `evm/gen.py`, the vectors; `formal/Tests/Spec.lean`, the known answers of the randomizer.
- `sign` tries `R0`, `R0 + 1`, … and takes the first whose top leaf is kept. For standard users that is one try in 256 on average, so a vector takes `R0` itself once in 256.
- None does. The standard vector of `formal/Tests/Spec.lean` takes `R0 + 52`, and says so: `toNat R = toNat R0 + 52`.
- A signer that starts at `R0 + 1` makes every vector of the repository, byte for byte.

      # In sign of evm/sphincs.py.  The last argument had no "+ 1".
      selected = randomizer(P, root, b, m, int.from_bytes(o[:N], "big") + 1)
      $ python3 scripts/check.py            # ok: no generated file changes.
      $ python3 -m unittest discover -s evm
      OK
      $ (cd evm && forge test)
      36 tests passed, 0 failed

  The unit tests are those of pull request #80. They fail the same slip made in the loop of `randomizer`, started at 1, and pass it at the call.

- For automated users every top leaf is kept, so `R0` is always the randomizer: that signer would differ from the specification's on every signature. No vector is of that profile.
- Here: `the randomizer of a signature of sphincs.py` fails on the first case.

      ✗ the randomizer of a signature of sphincs.py failed after 1 test and 70 shrinks.
          forAll 18
          === failed
            lhs: some [25, 6, 120, 156, 177, 209, 15, 46, 102, 182, 45, 114, 16, 31, 112, 48, 252, 235]
            rhs: some [25, 6, 120, 156, 177, 209, 15, 46, 102, 182, 45, 114, 16, 31, 112, 48, 252, 236]

- The property gives `sphincs.sign` a key made by hand, which keeps `2^b` top leaves for `b` from 13 to 20 and has no kept subtree; the search does not read it.
- Low in severity: such a signer still makes signatures that verify. It is a hole of the kind of issues #55 and #56.
- A test: a message whose `R0` lands in the kept leaves of the standard key, found in some 256 tries of the digest, as one more vector of `evm/gen.py` and one more `#guard` of `formal/Tests/Spec.lean`. Pull request #94 is the vector: with it `scripts/check.py` stops on the change above.
- Three more changes of one line pass the same checks, each at the automated profile: P9, P11 and P12 of the seeded faults below.

### 2. No driver compared a whole signature of the automated profile

Finding 6 of the README.

- Where: `slow-property`, and the properties of the automated profile in `spec-property`.
- A key of the automated profile, `b = 20`, takes hours to make, and is made nowhere. Of an automated signature of `sphincs.sign` the properties read the randomizer, the length, the top path, and since `e1b1142` the top layer on a key whose top leaf is small: none compared the rest.
- P15 below signs a zero FORS key at layer 0 of an automated signature, and leaves the rest as it was:

      # In sign of evm/sphincs.py, after fors_sign.
      if b == AUTOMATED:
          M = bytes(N)

  With P15 `scripts/check.py` and the unit tests pass, and so does every property of `e1b1142` in the five drivers.
  The property below fails on its first case:

      ✗ a whole signature of the automated profile is that of sphincs.py, on a key whose top nodes are numbered failed after 1 test and 0 shrinks.
          the one-time signature of layer 0 differs from Spec.sign

- Here: `a whole signature of the automated profile is that of sphincs.py, on a key whose top nodes are numbered`, of `slow-property`. `sphincs.sign` signs at `b = 20` for a key whose kept nodes are numbered, as in `the top path of a signature`, and the specification signs for the same key, given the sibling of each ancestor of the top leaf that `sphincs.sign` took; the two are compared part by part. Run alone, it took 122 s.
- The signature is of a key made by hand, and no public key of a real automated key verifies it.

### 3. No check holds the number of attempts of a search to the specification's

Finding 7 of the README.

- Where: `ATTEMPTS` of `evm/sphincs.py`; `bounded` of `oracle/spec.py`.
- The two searches of `sphincs.py`, of a randomizer and of a counter, stop at `sphincs.ATTEMPTS`, read at the call. The oracle sets it for each search that it compares, so that the searches are held to the specification at any number of attempts, and no property read the value of `sphincs.py` itself.
- At `2^31` a search for a counter, which takes one value in 2,017, fails with a chance below `e^(-10^6)`, and one for a randomizer below `e^(-2^21)` at the standard profile: a signer that stops there makes every signature that a run can make.
- P16 makes `ATTEMPTS` of `sphincs.py` `2^31`, and L15 makes that of the specification `2^31`. Every property of `e1b1142` passes each. With P16 `scripts/check.py` and the unit tests pass. With L15 `lake build Proof.Spec.LiftSpec` builds, and `lake build Proof.Spec.BridgeSign` fails at lines 530 and 1524, where the attempts of the proofs, `2^32`, are held to `ATTEMPTS`. The property below fails each on its first case:

      ✗ the parameters of the specification are those of sphincs.py failed after 1 test and 0 shrinks.
          ATTEMPTS of the specification is 4294967296
          === failed
            lhs: some "2147483648"
            rhs: some "4294967296"

- Here: `the parameters of the specification are those of sphincs.py` holds every constant that both define, one by one: `N`, `K`, `A`, `V`, `W`, `T`, `MSG_LEN`, `SIG`, `ATTEMPTS`, the heights, the two profiles, `TAG`, `CONTEXT`, `FRAME` and the ten types of address.

### 4. No check makes an automated key with `sphincs.keygen`

Finding 8 of the README.

- Where: `keygen` of `evm/sphincs.py`; `keygen` of `oracle/signer.py`.
- `sphincs.keygen` refuses a `b` that is no profile, so the oracle makes the keys of the other properties with `sphincs.STANDARD` set to their `b` for the call.
- A body of `keygen` that reads `STANDARD` where it should read `b` then makes the right key at every height that a property draws, and at the standard profile. It differs at the automated profile alone, whose key is made nowhere, here or upstream.
- P17 builds the kept tree of `2^STANDARD` leaves at any profile, and P18 takes the root at the height of the standard profile. With each `scripts/check.py`, the unit tests and every property of `e1b1142` pass. The property below fails each on its first case, shrunk to a key of one leaf made under the name `AUTOMATED`:

      ✗ sphincs.keygen reads b, not the names of the two profiles failed after 1 test and 4 shrinks.
          forAll 0000000000000000000000000000000000000000000000000000000000000000
          forAll 0
          the key made with AUTOMATED set to 0: the specification gives e4c640ab…

- Here: `sphincs.keygen reads b, not the names of the two profiles` makes each key twice, with either name set to `b`, and requires the key of the specification of both.

### 5. No check gives `sphincs.verify` a signature of a message of another length

Finding 9 of the README.

- Where: the first line of `verify` in `evm/sphincs.py`.
- P20 leaves out its check of the length of the message: `if len(pk) != 2 * N or len(sig) != SIG:`. A message of another length then reaches the digest, and the verifier refuses at the root any signature that was not made for it.
- The properties gave `sphincs.verify` a message of another length only with a signature of another message (`the verifier, and its cost`), or with a signature of one byte repeated (`a part of another length is refused before any call`). `sphincs.sign` refuses such a message, as the specification does, so no signer of the repository makes a signature of one; the verifier on chain takes the message in two words of the call, 40 bytes always.
- A signer without that check makes one, and P20 takes it, where `Spec.verify` refuses it before any call.
- With P20 `scripts/check.py`, the unit tests and every property of `e1b1142` pass. The property below fails on its first case, at the empty message:

      ✗ a signature of a message of another length is refused by both verifiers failed after 1 test and 2 shrinks.
          a signature of 6772 bytes, which sphincs.verify at a MSG_LEN of 0 answers true
          === failed
            lhs: "true"
            rhs: "false"

  `a part of another length is refused before any call`, as changed for finding 6 below, fails it too, at its third case: `sphincs.verify` hashes an empty message 190 times before it refuses.
- Here: `a signature of a message of another length is refused by both verifiers` has `sphincs.sign` sign the message with `MSG_LEN` set to its length for the call. It requires of `sphincs.verify` as it stands the answer of `Spec.verify`, and that `sphincs.verify` at that `MSG_LEN` take the signature, so that each case is a signature in all but its length.

### 6. No check holds `sphincs.verify` to refuse a part of another length before it hashes

Finding 10 of the README.

- Where: the first line of `verify` in `evm/sphincs.py`.
- P21 leaves out the check of the length of the key instead: `if len(m) != MSG_LEN or len(sig) != SIG:`. No answer changes, since a root of another length is equal to none, but `sphincs.verify` hashes the parts before it refuses them, where the specification refuses before any call.
- `the verifier answers as the specification, hash by hash`, of `evm-property`, holds the hash inputs of `sphincs.verify` to those of the specification, but on calls of the verifier on chain, whose key and message are words of the call and have their lengths always.
- With P21 `scripts/check.py`, the unit tests and every property of `e1b1142` pass. The property below, as changed here, fails at its third case:

      ✗ a part of another length is refused before any call failed after 3 tests and 46 shrinks.
          a key of 0 bytes, a message of 40, a signature of 6772
          === failed
            lhs: "false\t190"
            rhs: "false\t0"

- Here: `a part of another length is refused before any call` asked that of the specification alone. It now asks the oracle for the calls of Keccak-256 of `sphincs.verify` too, and requires none, as the specification makes none.

### 7. Since #120 no check holds the signer of `sphincs.py` to a known answer

Finding 11 of the README. Found on 2026-12-23, at `395169f`; it stands there.

- Where: `scripts/check.py`, `evm/test_sphincs.py` and `.github/workflows/ci.yml`; `evm/gen.py`, which #120 removed.
- Up to `27c690a`, `scripts/check.py` made the vectors of the Foundry test again with `sphincs.keygen` and `sphincs.sign`, and said that they were stale when a change of the signer changed them: P2 to P6 of the seeded faults below.
- #120 removed `evm/gen.py` with the generated verifier. The vectors of `evm/test/LeanSphincs.t.sol` are now bytes that no check makes again.
- Of `sphincs.py`, `scripts/check.py` runs `verify` on the first vector. The unit tests run `keygen` and `sign` over mocks, and once whole at small parameters, where they require that the signature verifies and that signing again gives the same bytes.
- So a signer that makes other keys or other signatures, which its own verifier takes, passes what the workflow runs. Four of those five faults do, each written again from its line of the table below and put alone in a clean export of `395169f`:

  | | Fault | `scripts/check.py` | The unit tests, 12 | `wallet/key_derivation.py --check` |
  | --- | --- | --- | --- | --- |
  | P2 | the secrets of a FORS tree are read at the address of tree `c`, not of its first leaf | passes | pass | passes |
  | P3 | the secrets do not depend on the seed | passes | pass | fails |
  | P4 | the first randomizer does not depend on the secret `prf` | passes | fail: `test_sign_takes_first_randomizer`, of #94 | passes |
  | P5 | the surrogates are read at the address of the keys | passes | pass | fails |
  | P6 | the profile does not enter the key derivation | passes | pass | fails |

      # In secrets of evm/sphincs.py.  The hash had "+ S" after the address.
      return chunks(shake256(P + address, count * N), N)
      $ python3 scripts/check.py
      ok: evm/ bytecode and wrapper match asm/, formal/StatementsCheck.lean matches scripts/scheme.py, and formal/leanSphincs.lean imports every project module
      $ python3 -m unittest discover -s evm
      Ran 12 tests in 1.125s
      OK
      $ make -C evm test
      Ran 1 test suite in 9.77s (9.75s CPU time): 41 tests passed, 0 failed, 0 skipped (41 total tests)

- With P3 every secret of a key is a function of its public parameter `P`.
- `wallet/key_derivation.py --check` makes three public keys of the standard profile with `sphincs.keygen` and looks for them in `wallet/key-derivation.md`: it fails P3, P5 and P6, which change a key. Neither the workflow, `scripts/check.py` nor the Makefile runs it; the open pull request #152 puts it in the workflow. Nothing holds a signature: P2 passes it too.
- The vectors are still what the signer makes. All 37, the 10 that the verifier accepts and the 27 that it refuses, made again on 2026-12-23 by `sphincs.py` at `395169f` from the seeds and the messages of `evm/gen.py` at `27c690a`, are the keys, the messages and the signatures of the Foundry test, byte for byte.
- Here: `spec-property` fails each of the five at `395169f`, run against eight of its properties.

  | | `spec-property` fails |
  | --- | --- |
  | P2 | a FORS signature of one tree or two; a whole signature; the known answers of `formal/Tests/Spec.lean` |
  | P3 | the secrets of one SHAKE256 read; a FORS signature of one tree or two; key generation at any pruning height; one layer of a signature; a whole signature; the known answers |
  | P4 | the randomizer of a signature of `sphincs.py`; a whole signature; the known answers |
  | P5 | key generation at any pruning height; one layer of a signature; a whole signature; the known answers |
  | P6 | key generation at any pruning height; the first read of key generation at the two profiles; one layer of a signature; a whole signature; the known answers |

  `the known answers of formal/Tests/Spec.lean are those of sphincs.py` makes the standard key and signature of that file again with `sphincs.py`: a known answer of the signer, of the kind that the repository no longer checks.

- `the vectors of the Foundry test are those that sphincs.py signs` is the check that #120 removed, as a property: `oracle/foundry.py` signs the 37 again, as `sources` of `evm/gen.py` did at `27c690a`, and each must be the key, the message and the signature of its label in the test. One case, 23 s. It fails each of the five, and names the vectors and the first part of each that differs:

  | | Vectors that differ | From |
  | --- | --- | --- |
  | P2 | 37 of 37 | the FORS openings |
  | P3 | 37 of 37 | the key |
  | P4 | 33 of 37 | the randomizer |
  | P5 | 33 of 37 | the key |
  | P6 | 33 of 37 | the key |

      37 of the 37 vectors of the Foundry test are not what sphincs.py signs, each named with the first part that differs: python_key0_0 (the FORS openings), python_key0_1 (the FORS openings), ...

  The four that P4, P5 and P6 leave are `python_top_leaf_fffff` to `python_top_leaf_80000`: the generator made their keys of one top leaf and their randomizers itself, with `secrets`, `wots_pk`, `fors_sign` and `wots_sign` of `sphincs.py`, and not with its `keygen` and `sign`.
  The vector at a high counter is named after the counter that the generator found, `python_counter_fedcc9c1`: it is compared under the rest of its label, so a signer that finds another counter fails on its bytes and not on its name.

- Low in severity, and a hole of the checks as findings 1 to 6 are: the signer of the repository has none of these faults. `sphincs.py` made every vector that the verifier and the specification are tested on, though, and since #120 a change of it is held to nothing but its own verifier.
- A test: the key and the signature of one seed and one message as bytes in `evm/test_sphincs.py`. `python_key0_0` is one: `sphincs.keygen(bytes([9]) * 32, 10)`, and the message `(keccak256(b"message\x00") + keccak256(b"message, end\x00"))[:40]`. With the hashes of pycryptodome the two keys and the four signatures `python_key0_0` to `python_key1_3` take 8 s.

Findings 6 to 11 of the README are holes of the checks, of the kind of its finding 3; none is a defect of the signer or of the verifier.

At `395169f` a unit test fails the fault of each of findings 6 to 10 of the README.
Pull request #140, merged on 2026-12-21 as `ccfec6c`, added the tests of findings 7, 9 and 10 of the README: the constants of `sphincs.py` read against `formal/Scheme/Spec.lean`, a message of another length in `verify`, and the lengths checked before any hash.
P15, P17 and P18, of findings 6 and 8, fail the test of #120 that makes a key, signs and verifies under both names of a profile, at small parameters.
"At `395169f`" below has each fault.

## Seeded faults

Each fault was put in alone, the checks run, and the fault taken out.

### In `evm/sphincs.py`

"Upstream" is `scripts/check.py`, then `scripts/check.py --write` and `forge test`.
P1 and P7 to P12 were seeded again on `e9adf0e`, since pull request #80 rewrote the lines of most; there "Upstream" is `scripts/check.py` and the unit tests of `evm/test_sphincs.py`, which neither it nor the README runs.

| | Fault | Upstream | `spec-property` |
| --- | --- | --- | --- |
| P1 | the signer takes the second counter whose digits sum to the target | caught: an assertion of `evm/gen.py`, and two unit tests | fails: the search of a counter; a one-time signature; one layer of a signature; a whole signature |
| P2 | the secrets of a FORS tree are read at the address of tree `c`, not of its first leaf | stale vectors; written again, 36 tests pass | fails: a FORS signature; a whole signature |
| P3 | the secrets do not depend on the seed | stale vectors; written again, 36 tests pass | fails: the secrets of one read, and six more |
| P4 | the first randomizer does not depend on the secret `prf` | stale vectors; written again, 36 tests pass | fails: a whole signature |
| P5 | the surrogates are read at the address of the keys | stale vectors; written again, 36 tests pass | fails: key generation; one layer of a signature; a whole signature |
| P6 | the profile does not enter the key derivation | stale vectors; written again, 36 tests pass | fails: key generation; one layer of a signature; a whole signature |
| P7 | the search of a randomizer starts one after the first | passes, nothing is stale; in the loop of `randomizer`, three unit tests fail | fails: the randomizer of a signature of `sphincs.py` (finding 1); the search inside `sphincs.sign`; in the loop, the search of a randomizer too |

- For P2 to P6 `scripts/check.py` says that `evm/test/LeanSphincs.t.sol` is stale and to run `scripts/check.py --write`; after that and `evm/gen.py --measure` nothing fails. It says that the signer changed, not that it left the specification.
  At `395169f` it says nothing of four of them: finding 7.
- With P3 every secret of a key is a function of its public parameter `P`.
- P7 passed a first run of `spec-property`: the search of the Python was inside its `sign`, and the property that compared the searches ran a copy of those lines in the oracle. The property of finding 1 was added for it. The search is now `sphincs.randomizer`, which that property runs.

Five more, each of one line, in what the driver did not run of `sphincs.py`:

| | Fault | Upstream | `spec-property` |
| --- | --- | --- | --- |
| P8 | the search of a randomizer does not wrap at `2^144` | passes `scripts/check.py`; a unit test fails | fails: the search of a randomizer; the search inside `sphincs.sign`, across the wrap |
| P9 | the profile enters the key derivation modulo 16 | passes, nothing is stale | fails: the first read of key generation at the two profiles |
| P10 | `sign` takes a message of any length | passes `scripts/check.py`; a unit test fails | fails: a message of another length is refused by both signers |
| P11 | `keygen` refuses the automated profile | passes, nothing is stale | fails: the first read of key generation at the two profiles |
| P12 | the top path of a signature stops at 17 siblings | passes, nothing is stale | fails: the top path of a signature of `sphincs.py`, at the two profiles |

- The driver as it was could see none of them, and each property named was written for one.
- P8: the first randomizer of a signature is a hash, never near `2^144`, and the property on the wrap held the specification to the lines of the search repeated in the oracle.
- P10: nothing signed a message of another length.
- P9, P11 and P12 showed at the automated profile alone, whose height changed from 18 to 20 in #90. The oracle makes those keys around the check of `keygen`, so the check never ran.
- With P9 an automated key is derived as profile 2. With P11 there is no automated key. With P12 an automated signature is 5,628 bytes, and no verifier takes it. No vector is of that profile (finding 1), so the checks of the repository pass all three.

Seven more, each of one line, put in `evm/sphincs.py` at `27c690a` on 2026-12-15. Each was run through the five drivers at 100 cases, and then `scripts/check.py` and the unit tests of `evm/test_sphincs.py`, the "Upstream" of this table.

| | Fault | Upstream | The drivers |
| --- | --- | --- | --- |
| P13 | `wots_sign` searches its counter from 1 | passes `scripts/check.py`; three unit tests fail | `spec-property` fails: a one-time key whose least counter is 0, 1 or 2 |
| P15 | an automated signature signs a zero FORS key at layer 0 | passes | `slow-property` fails: a whole signature of the automated profile (finding 2) |
| P16 | the searches stop at `2^31` attempts | passes | `spec-property` fails: the parameters (finding 3) |
| P17 | `keygen` builds the kept tree of `2^STANDARD` leaves at any profile | passes | `spec-property` fails: `sphincs.keygen` reads `b` (finding 4) |
| P18 | `keygen` takes the root at the height of the standard profile | passes | `spec-property` fails: `sphincs.keygen` reads `b` (finding 4) |
| P20 | `verify` does not check the length of the message | passes | `spec-property` fails: a signature of a message of another length (finding 5); a part of another length |
| P21 | `verify` does not check the length of the key | passes | `spec-property` fails: a part of another length (finding 6) |

- Every property that the table does not name passed each, in all five drivers. Of the properties named, `a part of another length is refused before any call` is of `e1b1142`, and is changed here for finding 6; the others were added here.
- P13 signs as the specification unless the least counter of the value is 0, which it is for one value in 2,017. `a one-time key whose least counter is 0, 1 or 2` asks the oracle for such a value, and fails on its first case: the specification finds the counter 0, and `sphincs.wots_sign`, stopped at one attempt, finds none.

### At `395169f`

`evm/sphincs.py` at `395169f` is the file of `27c690a` but for a line of its docstring.
On 2026-12-23 each fault of the three tables above whose text is kept was put alone in a clean export of `395169f`, with no suite in it, and `scripts/check.py` and the unit tests of `evm/test_sphincs.py` run, as the workflow runs them.
The unit tests are 12: #120 added one, #94 one, #140 three.
`scripts/check.py` passes every fault of the table: of `sphincs.py` it runs `verify` on one vector.

| | The unit tests | `spec-property` at `395169f` |
| --- | --- | --- |
| P1 | fail: `test_wots_counter_first_last_and_exhaustion` | fails: the search of a counter; a one-time signature |
| P7, at the call | fail: `test_sign_takes_first_randomizer`, `test_randomizer_exhaustion_propagates_to_sign` | fails: the randomizer of a signature of `sphincs.py`; the search inside `sphincs.sign` |
| P7, in the loop | fail: those two, `test_randomizer_first_attempt_for_automated_profile`, `test_randomizer_wrap_and_last_attempt` | fails: those two; the search of a randomizer, across the wrap and at an edge |
| P8 | fail: `test_randomizer_wrap_and_last_attempt` | fails: the search of a randomizer, across the wrap and at an edge; the search inside `sphincs.sign` |
| P9 | pass | fails: the first read of key generation at the two profiles |
| P10 | fail: `test_wrong_message_length_returns_none` | fails: a message of another length is refused by both signers |
| P11 | fail: `test_unmocked_keygen_sign_verify_roundtrip` | fails: the first read of key generation at the two profiles |
| P12, one sibling short at `b = 20` | fail: `test_unmocked_keygen_sign_verify_roundtrip` | fails: the top path of a signature of `sphincs.py`, at the two profiles |
| P13 | fail: `test_wots_counter_first_last_and_exhaustion` | fails: a one-time key whose least counter is 0, 1 or 2 |
| P15 | fail: `test_unmocked_keygen_sign_verify_roundtrip` | `slow-property` fails: a whole signature of the automated profile |
| P17, P18 | fail: `test_unmocked_keygen_sign_verify_roundtrip` | fails: `sphincs.keygen` reads `b`, not the names of the two profiles |
| P16 | fail: `test_constants_are_those_of_the_specification` | fails: the parameters of the specification are those of `sphincs.py` |
| P20 | fail: `test_verify_refuses_a_message_of_another_length`, `test_verify_input_checks_precede_hashing` | fails: a signature of a message of another length is refused by both verifiers; a part of another length is refused before any call |
| P21 | fail: `test_verify_input_checks_precede_hashing` | fails: a part of another length is refused before any call |

- The last column is of a run of the properties that the faults were written against, on the suite at `395169f`: a fault fails the properties named and passes the others of that run. The rest of the driver was not run on the faults.
- P9 is what stands of finding 1: an automated key derived as profile 4 signs and verifies, and nothing upstream holds a key of that profile to a known answer.
- With `ATTEMPTS` of `formal/Scheme/Spec.lean` made `2^31`, L15 below, `test_constants_are_those_of_the_specification` fails as well.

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

Four more, each of one line:

| | Fault | `spec-property` |
| --- | --- | --- |
| L10 | the profile enters the key derivation modulo 8 | fails: the first read of key generation at the two profiles |
| L11 | `sign` takes a message of any length | fails: a message of another length is refused by both signers |
| L12 | `verify` takes an empty message | fails: a part of another length is refused before any call |
| L13 | the automated profile keeps `2^17` top leaves | fails: the two profiles; the first read of key generation at the two profiles |

- The driver as it was could see none of them: key generation ran at heights 0 to 7, where `b` modulo 8 is `b`; nothing gave `sign` a message of another length, or `verify` an empty one; nothing read `Profile.b`.
- Put in again on 2026-12-23, in `formal/Scheme/Spec.lean` at `395169f` with L13 at `2^19`, each fails the properties named, and no other of the nine it was run against.
- They were not run against `evm-property`, nor against the build of `formal/`.

Two more, put in at `27c690a` on 2026-12-15, each run through the five drivers at 100 cases and `lake build Proof.Spec.LiftSpec`:

| | Fault | `spec-property` | The build of `formal/` |
| --- | --- | --- | --- |
| L14 | the search of a randomizer takes the top leaf `2^b` too | fails: the search of a randomizer at an edge of the kept leaves; the search of a randomizer, across the wrap; a whole signature | `LiftSpec` fails |
| L15 | the searches stop at `2^31` attempts | fails: the parameters (finding 3) | `LiftSpec` builds; `BridgeSign` fails |

- `evm-property`, `slow-property`, `hash-property` and `gate-property` passed each.
- L14 shows when a search meets the top leaf `2^b` before a kept one. `the search of a randomizer at an edge of the kept leaves` asks the oracle for a start whose top leaf is `2^b - 1` or `2^b`, for `b` from 0 to 20, and failed at its second case. In this run two properties of `e1b1142` failed it as well, by their draws: `the search of a randomizer, across the wrap` at its 87th case, and `a whole signature` at its second.

## What was not found upstream

The issues and pull requests of `ethereum/lean-sphincs` up to #71 were read on 2026-12-11, and the titles of #87 to #167 on 2026-12-23.
Of those, #142, open, tests key generation and the top path at the automated profile, for #89, and #152, open, runs `wallet/key_derivation.py --check` in the workflow; none holds a signature of `sphincs.py` to its bytes (finding 7). The test of #142 runs over mocks of `wots_pk` and `merkle`, and computes the `P` that it expects with `bytes([sphincs.AUTOMATED])`: as read, and not run, it would fail P6 and pass P2, P3 and P5.
Pull request #58 added a vector at a counter that is not the least; nothing there is about the randomizer.
Pull request #80, merged that day, made the search of a randomizer a function and tests it over mocks: a loop that starts at 1 fails there, and a `sign` that hands it `R0 + 1` passes.
