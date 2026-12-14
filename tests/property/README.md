# Property tests

Property tests of leanSPHINCS, written with [lean-hedgehog](https://github.com/hedgehogqa/lean-hedgehog).
A driver generates inputs, runs the Lean specification over Keccak-f[1600], and requires the same answer of the Python signer or the EVM verifier.

## Drivers

| Driver          | Holds                                                   | To                                                  | 100 cases  |
| --------------- | ------------------------------------------------------- | --------------------------------------------------- | ---------- |
| `hash-property` | `Scheme/Keccak.lean`, `Scheme/Shake.lean`               | hashlib, pycryptodome, FIPS 202                     | 10 s       |
| `spec-property` | each function of `Scheme/Spec.lean`, and its signer     | `evm/sphincs.py`; `scripts/scheme.py` for the costs | 10 min 51 s |
| `evm-property`  | the answer, the hash inputs and the gas of the verifier | `Spec.verify`, `evm/sphincs.py`, `evm/gas.json`     | 10 min 1 s |
| `gate-property` | the record `formal/BUILT`                               | a change of one file of `formal/`                   | 10 s       |

`slow-property` runs the key generation and the signer of `Scheme/Spec.lean` at the standard profile, `b = 10`, against the same two: one case, 3 min 21 s.

The times of `spec-property` and `evm-property` are of runs side by side on 2026-12-14.

## Start here

| Task                                | Read                                             |
| ----------------------------------- | ------------------------------------------------ |
| See what was tested, and what found | [findings/](findings/), one file per driver      |
| Read a property                     | [Property/](Property/), one file per driver      |
| See how a key or a call is drawn    | [Property/Evm/Call.lean](Property/Evm/Call.lean) |
| See where an answer comes from      | [oracle/](oracle/), one process per driver       |

This is a Lake package of its own. Nothing under `formal/`, `evm/` or `scripts/` is changed, and `formal/BUILT` is untouched.

## Run

```sh
(cd formal && lake exe cache get && lake build Scheme.Spec)  # once: Mathlib's files, and the scheme
(cd evm && forge build)                                      # once: the bytecode of the verifier
cd tests/property
python3 -m venv .venv
.venv/bin/pip install -r oracle/requirements.txt
.venv/bin/pip install --no-deps ethereum-execution==2.20.0
lake exe hash-property                                       # 100 cases of each property
lake exe spec-property
lake exe evm-property
lake exe gate-property
lake exe evm-property 300                                    # another number of cases
lake exe slow-property                                       # one key of the standard profile, one signature
```

| Variable                       | Effect                                                    |
| ------------------------------ | --------------------------------------------------------- |
| `HEDGEHOG_ONLY`                | run the properties whose names hold one of these parts    |
| `HEDGEHOG_RECHECK`             | run again the one case that a failure report names        |
| `HEDGEHOG_SHRINK_TRIES`        | the shrinks a failing property may try, 0 for none        |
| `MADHOUSE=1`                   | run the scenario of `evm-property` as random sequences    |
| `LEANSPHINCS_VERIFIER_RUNTIME` | a file of runtime bytecode to run in the verifier's place |

A report gives the share of each kind of case. The minimums of those shares are asked from 300 cases on: 200 of `spec-property`, 100 sequences of the scenario. A property that runs a part of the cases is asked from the tests it runs at that number. A shorter run prints the number: "at least 3%, asked from 300 tests".

## Findings

| # | Finding                                                                                         | State                               |
| - | ----------------------------------------------------------------------------------------------- | ----------------------------------- |
| 1 | A refused call could use more gas and hashes than the stated worst case                         | fixed upstream by #67               |
| 2 | The Foundry test never varied the encoding of a call: three wrong verifiers passed all 38 tests | fixed upstream by #72               |
| 3 | No vector takes the first randomizer, and none is of the automated profile                      | stands: issue #89, pull request #94 |
| 4 | `formal/BUILT` does not cover the lakefile, the toolchain or the manifest                       | stands                              |
| 5 | `formal/BUILT` is taken over the sources joined end to end, without their names                 | stands                              |

Findings 4 and 5 are properties in a group that must fail: the driver fails when one passes. Finding 3 is a seeded fault that the checks of the repository pass.
So was finding 2, until #72: each of its three verifiers now fails ten of the 38 tests.
Of 44 faults seeded in the signer, the specification and the verifier, the drivers catch each at 100 cases; [findings/](findings/) lists them.
No disagreement was found between the three on what a signature is.

## Not covered

Key generation and signing at `b = 20` in Lean, for their time; at `b = 10` they run in `slow-property`, one case in 3 min 21 s. The searches of the signer past a few thousand attempts. `evm/gen.py` at other parameters. The proofs.
