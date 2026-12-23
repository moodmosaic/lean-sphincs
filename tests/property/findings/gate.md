# The record of the Lean build: property tests

Retired.
Pull request #129 (`ba93f9f`, 2026-12-18) removed `formal/BUILT` and `scripts/check.py --built`, which is all that this driver held.
The driver `Property/Gate.lean` and its oracle `oracle/gate.py` were removed from the suite after it: on `395169f` the oracle stops at the missing `formal/BUILT` before the first case.

Both findings below are closed by the removal: no record is left to be stale.
`scripts/check.py` now says that it does not run `lake build`, and the job `Lean` of `.github/workflows/ci.yml` runs the build.

What `scripts/check.py` checks of the sources of `formal/` at `395169f` is that `formal/leanSphincs.lean` imports every module under `Model/`, `Scheme/`, `Statements/` and `Proof/` (#114).
By hand, on a clean export of `395169f`:

| Change | `python3 scripts/check.py` |
| --- | --- |
| an empty `formal/Proof/ZzAdded.lean` added | `DIFFERS`: a missing import |
| `formal/Scheme/Shake.lean` renamed to `Shake.lean.lean` | `DIFFERS`: a missing import, and an import of a module that is not there |
| an empty source added under `formal/Tests/`, or at the top of `formal/` | `ok` |
| `formal/Tests/Spec.lean` renamed | `ok` |
| the last line of `verify` in `formal/Scheme/Spec.lean` made `pure (decide (M = M))` | `ok` |

The last three are outside what the check claims: it reads the names of the modules of four directories, and the build is the check of the rest.
No property of the suite holds that check.

The rest of this file is the record as it stood at `e9adf0e`, with the driver that it names.

    cd tests/property
    lake exe gate-property 100

`python3 scripts/check.py` ends with "formal/ is the tree built last" when the record is current.
It compares `formal/BUILT`, which `scripts/check.py --built` writes after a build, with a hash of the Lean sources.
The build takes long, and the repository has no workflow that runs it, so that line is what a reader has.

The oracle copies `formal/`, `scripts/` and `evm/` to a temporary directory, makes one change there, runs `scripts/check.py --built` on the copy, and says whether the record changed.
Every change is undone before the next.

At `2996a48` the repository's own `formal/BUILT` was not the record of its tree: `python3 scripts/check.py` printed `DIFFERS: formal/ changed since the build that formal/BUILT records`.
On such a tree the oracle says so and goes on, since it compares each change with the record of its copy.
The commands by hand below print `ok` on a tree whose record is current, as `28e21de` was and `e9adf0e` is.

## What was tested

| Property | Change | Cases | Result |
| --- | --- | --- | --- |
| a bit of a Lean source changes the record | one bit of one of the 548 `*.lean` files under `formal/` | 100 | pass |
| a bit of the build's configuration changes the record | one bit of `formal/lakefile.toml`, `formal/lean-toolchain` or `formal/lake-manifest.json` | 100 | **fails: finding 1** |
| a line moved from a source to the next changes the record | the last line of a source, moved to the start of the source after it in the order of the record | 100 | **fails: finding 2** |
| a source renamed changes the record | `X.lean` renamed to `X.lean.lean` | 100 | **fails: finding 2** |
| an empty source added changes the record | an empty `XAdded.lean` next to `X.lean` | 100 | **fails: finding 2** |

The four that fail are in the group `gate, findings`, which passes while they fail.

## Findings

### 1. The record does not cover the files that say what is built, and with what

- Where: `scripts/check.py`, the block under "formal/BUILT: the Lean sources of the last build".
- The record is the SHA-256 of the bytes of every `*.lean` file under `formal/` outside `.lake`.
- `formal/lakefile.toml`, `formal/lean-toolchain` and `formal/lake-manifest.json` are not in it.
- Counterexample, shrunk: bit 0 of byte 0 of `formal/lake-manifest.json` flipped; the record is the same.
- By hand, on a clean checkout:

      sed -i 's/defaultTargets = \["leanSphincs", "Checks", "Tests"\]/defaultTargets = ["leanSphincs"]/' formal/lakefile.toml
      sed -i 's/warningAsError = true, //' formal/lakefile.toml
      sed -i 's/^rev = ".*"/rev = "0000000000000000000000000000000000000000"/' formal/lakefile.toml
      echo 'leanprover/lean4:v4.0.0' > formal/lean-toolchain
      python3 scripts/check.py

  It prints `ok: the generated files are current, evm/gas.json measures this verifier, formal/ is the tree built last`.

- What those files decide:
  - `lakefile.toml` names the default targets. Two of the three are `Checks` (`AxiomsCheck.lean`, `StatementsCheck.lean`) and `Tests`; without them `lake build` builds the proofs and checks neither the axioms nor the statements nor the known answers.
  - `lakefile.toml` sets `warningAsError = true` for those two libraries, which is what makes a `sorry` in a check file fail the build (pull request #37).
  - `lakefile.toml` names the revision of VCVio, and `lake-manifest.json` the revision of every dependency, Mathlib among them.
  - `lean-toolchain` names the compiler.
- So the tree can change in what `lake build` checks, or in what it checks it with, and the line stays.
- A fix: put the three files in the record.

### 2. The record is of the sources joined end to end, without their names

- Where: the same block: `hashlib.sha256(b"".join(open(p, "rb").read() for p in sources))`.
- The paths are sorted and then dropped, and nothing separates one file from the next.
- Counterexamples, shrunk:
  - the last line of `formal/AxiomsCheck.lean` moved to the start of `formal/Model/Correctness.lean`: the record is the same;
  - `formal/AxiomsCheck.lean` renamed to `formal/AxiomsCheck.lean.lean`: the record is the same, and the library `Checks` has lost a root;
  - an empty `formal/AxiomsCheckAdded.lean` added: the record is the same.
- Two trees that differ in where a declaration is, or in what a file is called, have one record.
- A fix: hash, for each file, its path, its length and its bytes.

Both are low in severity: `lake build` is the check, and the record only says that it ran.
The record is the only such statement in the repository, though, and `README.md` lists `scripts/check.py` among the three steps of "Verify".

## Checked once, by hand

`python3 formal/scripts/certificates.py regen` writes every certificate file again byte for byte, as `formal/README.md` says (16 jobs, 1 min 19 s).

## What was not found upstream

The issues and pull requests of `ethereum/lean-sphincs` up to #71 were read on 2026-12-11.
Issue #12 ("Three sources of truth") and pull request #37 are about what the check files state, not about what the record covers.
