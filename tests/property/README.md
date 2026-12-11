# Property tests

Property tests of leanSPHINCS, written with [lean-hedgehog](https://github.com/hedgehogqa/lean-hedgehog).

The repository holds one scheme three times: the Lean specification (`formal/Scheme/Spec.lean`), the Python signer (`evm/sphincs.py`) and the EVM verifier (`evm/src/LeanSphincs.sol`).
The theorems of `formal/` are about the first, over a random permutation.
They do not say that the Python or the bytecode is the specification, and they are not about Keccak-f[1600].
The tests of `formal/` run the specification's verifier on signatures that the Python made, and parts of its key generation on one key; they do not run its signer.

A driver here generates inputs, runs the specification over Keccak-f[1600], and requires the answer of another implementation.
When the two disagree, the input shrinks to the smallest that still does.

This is a Lake package of its own, outside `formal/`: the proofs gain no dependency, and `formal/BUILT` is untouched.
Nothing under `formal/`, `evm/` or `scripts/` is changed.

## Where an answer comes from

- The Python signer, function by function, run on the hashes of hashlib and pycryptodome (`oracle/spec.py`).
- The compiled verifier, run in the Python execution specs at Cancun (`oracle/evm.py`).
- hashlib, pycryptodome, and FIPS 202 written out step by step (`oracle/hash.py`, `oracle/fips202.py`).
- The cost model, `scripts/scheme.py`, and the gas model of `evm/gas.json`.
- An inverse: what a signer writes, the verifier reads back.
- A model: what a set of keys has signed says which bytes are a signature (`Property/Evm/Game.lean`).

## Running

```bash
(cd formal && lake exe cache get && lake build Scheme.Spec)   # Once: Mathlib's files, and the scheme.
(cd evm && forge build)                                        # Once: the bytecode of the verifier.
cd tests/property
python3 -m venv .venv
.venv/bin/pip install -r oracle/requirements.txt
.venv/bin/pip install --no-deps ethereum-execution==2.20.0
lake exe hash-property            # 100 cases of each property.
lake exe spec-property
lake exe evm-property
lake exe gate-property
lake exe spec-property 1000
```

A driver takes the number of cases as its argument.
`LEANSPHINCS_ORACLE_PYTHON` names another interpreter for the oracles.

Every driver takes its selection from the environment, as lean-hedgehog reads it.

- `HEDGEHOG_ONLY` holds parts of the names of the properties to run, separated by commas.
- `HEDGEHOG_RECHECK` holds the size and the two numbers of the seed that a failure report prints; the driver then runs that one case again.
- `MADHOUSE=1` makes the scenario of the EVM driver run random sequences of its commands, as many as there are cases; without it the scenario runs its script once.

A report lists the kinds of case that a property names, each with its share of the cases.
A kind with a minimum fails the property when a long run stays under it, so a generator that stops reaching a rule fails the run.
A long run is 200 cases of `spec-property`, 300 of `hash-property` and of `evm-property`, and 100 random sequences of the scenario; a shorter run prints the shares and is asked few of them.

A property that found something is kept in a group of findings that must fail, so that a run shows the counterexample.
The driver fails when such a property passes: the finding is gone, and the property moves to the passing group.
The two properties of finding 1 moved so when upstream fixed it.

## Drivers

| Driver | What it holds to what | Time at 100 cases |
| --- | --- | --- |
| `hash-property` | `Scheme/Keccak.lean` and `Scheme/Shake.lean` to hashlib, pycryptodome and FIPS 202; the pure sponge of `sphincs.py` to the same | 7 s |
| `spec-property` | every function of `Scheme/Spec.lean`, the signer whole, to `sphincs.py`; the calls of the permutation to `scripts/scheme.py` | 5 min 34 s |
| `evm-property` | the verifier's answer, its KECCAK256 inputs and its gas to the specification's verifier, to `sphincs.py` and to `evm/gas.json`; the three verifiers to a model of what was signed | 3 min 57 s |
| `gate-property` | the record of `scripts/check.py --built` to a change of one file | 10 s |

The times are of one run on a machine of 32 threads; a driver uses one of them, and its oracle another.
With `MADHOUSE=1` the EVM driver takes 13 minutes more at 100 cases: a random sequence is 1 to 12 commands, and each asks the three verifiers.

`LEANSPHINCS_VERIFIER_RUNTIME=<file> lake exe evm-property` runs another runtime bytecode with the same interface in the verifier's place, without the gas.
It was run that way on the Geas verifier of pull request #26: see `findings/evm.md`.

## What the drivers cover

### hash-property

Keccak-256 and SHAKE256 at every length of message and of output, the lengths around a block drawn often; Keccak-f[1600] on any state; every round constant, rotation and lane index against the formulas of FIPS 202; the padding at any first byte below `0x80`; the calls of the permutation of each hash.

### spec-property

Each row is one function of the specification, on generated arguments, against the function of the same name in `sphincs.py`.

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

The calls of the permutation are counted in each, and held to `scripts/scheme.py`: `STEP`, `LEAF`, `FORS_SIGN`, `LOWER_TREES`, `keygen(b)`, `keygen_calls(b)`, `VERIFY`, `VERIFY_CALLS`.
A whole signature costs what the model says for the searches it made: the randomizers it tried and the three counters it took.

A whole signature of the specification takes about 80 seconds, nearly all of it the sixteen SHAKE256 reads of 18,432 bytes at 5 seconds each, so a run makes few: two at 100 cases.
Key generation at the two profiles is not run: at `b = 10` it would take 40 seconds, at `b = 18` nearly three hours.
Its cost at any height is the model's at heights 0 to 7, which is the same formula.

### evm-property

One property draws a key, a message, a change and an encoding, and asks three verifiers.

- The keys keep `2^b` top leaves from any offset, as the single-leaf keys of `evm/gen.py` do, so the top leaf takes any value.
- The changes: none; a layer signed again at another counter; a layer signed at a digit sum of 339 or 341; a counter replaced by another that fits; a root that differs in one bit; a bit of any field; two parts exchanged; another message; another key; a shorter or a longer signature.
- The encodings: the one of `abi.encodeCall`; a byte that must be zero set; bytes between the head and the signature; bytes after it; less padding; a byte of the padding set; another length word; another offset word, into the head or past the end; call data cut short; another selector.

The verifier must answer as the specification answers on what the call data holds, and revert exactly when the ABI decoder of Solidity does.
The inputs of the KECCAK256 instructions that it runs must be the inputs of the specification's Keccak-256, in order, and no other.
No call may use more gas than the bound of `evm/gas.json`; on a signature whose digit sums are right, the gas is its model to the unit.

A second property signs for the key whose root differs in one bit: the signature reaches the root of the key, and only the comparison of the 144 bits refuses it.

Two more flip one bit of the counter of the top layer of a signature, where a refused call cost the most, and hold the call to the bound and to the 812 hashes of a verification. They are the properties of finding 1.

The scenario (`Property/Evm/Game.lean`) keeps a state: the signatures that keys have made, and for each one-time key the signatures it made.
A one-time key can sign the same value at more than one counter, and each of those fits any signature that passes through its place.

- Its commands sign a message, sign a layer of a signature again at another counter, put a signature together from parts of two, and flip a bit.
- After each, the specification, `sphincs.py` and the verifier must all answer as the model does: the bytes are a signature made, each of its one-time signatures any that was made in its place.
- Each command is a type with a `Command` instance, and `scenarioFrom` runs them: the script once, or random sequences of 1 to 12 with `MADHOUSE=1`.
- A sequence is generated before it runs, so a command is generated for the state that the ones before it lead to.

A verifier keeps no state, so the scenario reaches no rule that the first property cannot; it reaches signatures that no signer returned and that are valid, which the first property does not make.

### gate-property

`scripts/check.py` records the Lean sources of the last build in `formal/BUILT`.
The driver changes one file in a copy of the repository and requires the record to change.

## Findings

| | Finding | Where |
| --- | --- | --- |
| 1 | A refused call could use more gas, and run more hashes, than the bound that `README.md`, `evm/gas.json` and `scripts/scheme.py` gave as the worst case. Fixed upstream by pull request #67, of the same day; its two properties pass since. | `findings/evm.md` |
| 2 | The Foundry test never varies the encoding of a call: three verifiers that read it wrongly pass all 35 tests. | `findings/evm.md` |
| 3 | No vector takes the first randomizer, and none is of the automated profile: a signer that skips the first passes every check. | `findings/spec.md` |
| 4 | `formal/BUILT` does not cover the lakefile, the toolchain or the manifest. | `findings/gate.md` |
| 5 | `formal/BUILT` is taken over the sources joined end to end, without their names. | `findings/gate.md` |

No disagreement was found between the specification, the Python signer and the EVM verifier on what a signature is.

## Seeded faults

A fault was put in alone, the drivers run, and the fault taken out: 7 in `evm/sphincs.py`, 9 in `formal/Scheme/Spec.lean`, 11 in `evm/src/LeanSphincs.sol`.
`findings/spec.md` and `findings/evm.md` list each with what caught it.

| Where | Faults | Missed by the checks of the repository | Missed here, at 100 cases |
| --- | --- | --- | --- |
| `evm/sphincs.py` | 7 | 1, and 5 more once the vectors are written again | none |
| `formal/Scheme/Spec.lean` | 9 | not run: the tests of `formal/` are part of the long build | none |
| `evm/src/LeanSphincs.sol` | 11 | 4 | none |

Three faults passed a first run, and each changed a generator:

- the search of a randomizer is inside `sphincs.sign`, and the property compared a copy of its lines; a property on `sign` itself was added;
- a digit sum above the target is one counter in two hundred; the property on one-time keys now grinds a counter to 339 and to 341;
- a byte that must be zero shows only on a signature that would be accepted; the EVM driver now pairs such a signature with an odd encoding in half its cases.

A fault that a driver misses says where its generator does not reach. The labels of a report say the same without a fault: each rule the generator should reach has a name and a minimum.

## Checked once, by hand

- `python3 formal/scripts/certificates.py regen` writes every certificate file again byte for byte, as `formal/README.md` says (16 jobs, 1 min 19 s).
- The 390,040 gas of the README's calldata floor is `12,000 + 3,000 + 64 * 5,860`, with the figures of EIP-2780 and EIP-7976.
- The Geas verifier of pull request #26, in the place of the generated one: `findings/evm.md`.

## Layout

| Path | What it holds |
| --- | --- |
| `Property/Hash.lean`, `Spec.lean`, `Evm.lean`, `Gate.lean` | the drivers |
| `Property/Evm/Call.lean` | keys, changes, encodings and a call of the verifier |
| `Property/Evm/Game.lean` | the model of what was signed, and its commands |
| `Support/Gen.lean` | generators and hexadecimal |
| `Support/Run.lean` | the scheme run over Keccak-f[1600], its calls counted or kept |
| `Support/Layout.lean` | where the parts of a signature are |
| `Support/Oracle.lean` | an oracle process: one line in, one line out |
| `oracle/` | the oracles, and `requirements.txt` |
| `findings/` | what was found, with the commands that show it |

## Not covered

- Key generation and signing at `b = 10` and `b = 18` in Lean, for their time.
- The four searches of the signer past a few thousand attempts; the stop at `2^32` is not reached.
- `evm/gen.py` at other parameters than the scheme's.
- The proofs: a test says nothing about a theorem.
