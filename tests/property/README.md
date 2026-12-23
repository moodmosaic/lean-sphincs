# Property tests

Property tests of leanSPHINCS, written with [lean-hedgehog](https://github.com/hedgehogqa/lean-hedgehog).
A driver generates inputs, runs the Lean specification over Keccak-f[1600], and requires the same answer of the Python signer or the EVM verifier.
One more holds the key derivation of the wallet to its document, and another runs the verifier as a contract: its constructor, the check of its code hash, a caller that forwards gas, and the forks.

## Drivers

| Driver              | Holds                                                     | To                                                  | 100 cases   |
| ------------------- | --------------------------------------------------------- | --------------------------------------------------- | ----------- |
| `hash-property`     | `Scheme/Keccak.lean`, `Scheme/Shake.lean`                 | hashlib, pycryptodome, FIPS 202                     | 10 s        |
| `spec-property`     | each function of `Scheme/Spec.lean`, and its signer       | `evm/sphincs.py`; `scripts/scheme.py` for the costs | 12 min 6 s  |
| `evm-property`      | the answer, the hash inputs and the gas of the verifier   | `Spec.verify`, `evm/sphincs.py`, the Foundry test   | 11 min 21 s |
| `wallet-property`   | `wallet/key_derivation.py`                                | `wallet/key-derivation.md`, BIP-39, SLIP-0010       | 6 s         |
| `contract-property` | the initcode, the code hash of the library, forwarded gas | the statements of #154, EIP-150, EXTCODEHASH        | 40 s        |

`slow-property` runs the key generation and the signer of `Scheme/Spec.lean` at the standard profile, `b = 10`, against the same two; and the signer at the automated profile, `b = 20`, on a key whose top nodes are numbered, against `sphincs.sign`: one case of each, 4 min 7 s.

The times are of runs on 2026-12-23 on `395169f`, the three long ones side by side; those of `evm-property` and `contract-property` are of runs at `5b2293d`, one after the other.
The verifier is the Geas one of #120, `evm/asm/main.eas`, whose bytecode the repository commits.

## Start here

| Task                                | Read                                             |
| ----------------------------------- | ------------------------------------------------ |
| See what was tested, and what found | [findings/](findings/), one file per driver      |
| Read a property                     | [Property/](Property/), one file per driver      |
| See how a key or a call is drawn    | [Property/Evm/Call.lean](Property/Evm/Call.lean) |
| See where an answer comes from      | [oracle/](oracle/), one process per driver       |

This is a Lake package of its own. Nothing under `formal/`, `evm/`, `scripts/` or `wallet/` is changed.

## Run

```sh
(cd formal && lake exe cache get && lake build Scheme.Spec)  # once: Mathlib's files, and the scheme
cd tests/property
python3 -m venv .venv
.venv/bin/pip install -r oracle/requirements.txt
.venv/bin/pip install --no-deps ethereum-execution==2.20.0
lake exe hash-property                                       # 100 cases of each property
lake exe spec-property
lake exe evm-property
lake exe evm-property 300                                    # another number of cases
lake exe wallet-property
(cd ../../evm && forge build)                                # once: the library, as contract-property runs it
lake exe contract-property
lake exe slow-property                                       # the standard profile, and an automated signature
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

| #  | Finding                                                                                         | State                               |
| -- | ----------------------------------------------------------------------------------------------- | ----------------------------------- |
| 1  | A refused call could use more gas and hashes than the stated worst case                         | fixed upstream by #67               |
| 2  | The Foundry test never varied the encoding of a call: three wrong verifiers passed all 38 tests | fixed upstream by #72               |
| 3  | No vector takes the first randomizer, and none is of the automated profile                      | first half fixed upstream by #94    |
| 4  | `formal/BUILT` does not cover the lakefile, the toolchain or the manifest                       | closed: #129 removed the record     |
| 5  | `formal/BUILT` is taken over the sources joined end to end, without their names                 | closed: #129 removed the record     |
| 6  | No driver compared a whole signature of the automated profile                                   | covered here by `slow-property`     |
| 7  | No check holds the number of attempts of `sphincs.py`'s searches to the specification's         | fixed upstream by #140              |
| 8  | No check makes an automated key with `sphincs.keygen`                                           | covered here                        |
| 9  | No check gives `sphincs.verify` a signature of a message of another length                      | fixed upstream by #140              |
| 10 | No check holds `sphincs.verify` to refuse a part of another length before it hashes             | fixed upstream by #140              |
| 11 | Since #120 no check holds the signer of `sphincs.py` to a known answer                          | stands; covered here                |
| 12 | The Foundry test of the Geas verifier passes nine wrong verifiers                               | stands; covered here                |
| 13 | The check of `wallet/key_derivation.py` passes five wrong derivations                           | stands; covered here                |
| 14 | The Foundry test passes a library that checks the size of the code and not its hash             | stands; covered here                |

Findings 4 and 5 were properties in a group that must fail, of the driver `gate-property`, which went with the record; [findings/gate.md](findings/gate.md) keeps them. Findings 3 and 6 to 10 were each a seeded fault that the checks of the repository passed; those of 6 to 10 passed every property of `e1b1142` as well.
At `395169f` the unit tests of `evm/test_sphincs.py` fail every one of those faults but P9, of finding 3: an automated key derived as another profile.
So was finding 2, until #72; #120 has since replaced the verifier of that finding with the Geas one, which takes a single encoding of a call.
Findings 6 to 10 are in [findings/spec.md](findings/spec.md), with the property that fails each, and finding 13 is in [findings/wallet.md](findings/wallet.md).
[findings/contract.md](findings/contract.md) holds the statements that pull request #154 proves of the two bytecodes to the execution specs, which contradict none; it has finding 14, and eleven seeded faults, each of which fails a property.
Of 55 faults seeded in the signer, the specification and the generated verifier, the drivers caught each at 100 cases. Of 18 seeded in the Geas verifier at `395169f`, each fails a property on the call that it changes, and nine pass the 41 tests of Foundry: finding 12. Two of the first fourteen failed the gas of the vectors alone, until the properties that flip the bits of the head were added. Of five seeded in the wallet and one in its document, each fails `wallet-property`. [findings/](findings/) lists them.
Sweeps of one-line mutants of the three, screened and sampled through the drivers, found findings 9 and 10 and two faults of the verifier that `forge test` fails; [findings/sweeps.md](findings/sweeps.md) records what else they found.
No disagreement was found between the three on what a signature is, nor between the wallet, its document and the standards that the document cites.

`e1b1142` is the commit `tests: update the suite for #90 and add edge properties` of this branch, as it was on `27c690a`.

## Not covered

Key generation at `b = 20`, for its time: `slow-property` runs it at `b = 10`, and the signer at `b = 20` on a key whose top nodes are numbered. Three changes of `keygen` at `b = 19` or `b = 20` alone, of the sweep of [findings/sweeps.md](findings/sweeps.md), passed every driver; `lake build Proof.Spec.LiftSpec` fails each. The searches of the signer past a few thousand attempts. The init code `evm/bytecode/leansphincs_initcode.hex` and the library `evm/src/LeanSphincs.sol`, which `forge test` runs. Of the wallet, a phrase whose words are not one space apart, which the open pull request #148 is about. The check of the imports in `scripts/check.py`. The gas of an accepted call as a formula. The proofs.
