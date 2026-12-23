# Sweeps of one-line mutants

The seeded faults of [spec.md](spec.md) and [evm.md](evm.md) were chosen by hand.
To look for lines that no property reads, `evm/sphincs.py`, the verifier and the specification were changed line by line, each change a mutant; a screen told each from the clean code on a battery of calls of a few seconds, and a sample was run through the drivers.

The sweep of the verifier is of the generated one, which #120 replaced with `evm/asm/main.eas`; no sweep of the Geas verifier was run.

The sweeps were run at `34833cf`, whose `formal/`, `evm/` and `scripts/` are those of `27c690a`, on a port of the suite to the sizes of #90 made apart from `e1b1142`, with the properties of this branch.
They found the gaps that P20 and P21 of [spec.md](spec.md) are, and the faults V20 and V21 of [evm.md](evm.md); this file records what else they found, and how far that goes.

## `evm/sphincs.py`, by operator and number

Every line of code from `be32` to the end of `verify`: `<` and `<=` exchanged, and `>` and `>=`; `==` and `!=`; `<<` and `>>`; `+` and `-`; `and` and `or`; `^` made `|`, `%` made `//`, `*` made `+`; `is None` and `not in` negated; each integer up to 64 one up and one down.
257 mutants.
The screen: the constants, each function on random arguments, both searches at small numbers of attempts and across the wrap, key generation at heights 0 to 3 under the name of either profile, its first read at five heights, a signature of a standard key, one of a key whose top nodes are numbered at `b = 20`, and the verifier on flipped bits and on parts of other lengths.

| Screen | Mutants |
| --- | --- |
| an answer differs | 245 |
| the same answers | 6 |
| no answer in 300 s, or stopped for its memory | 6 |

- Of the six with the same answers, two are the same function at these sizes (`(K * A + 6) // 8` and `(K * A + 8) // 8` are 22), and one asks `secrets` for none at `b = 20`, which gives none. One takes the top leaf `2^b` in the search of a randomizer, as L14 of [spec.md](spec.md) does in the specification, and the drivers fail it. One leaves out the surrogates from `b = 5` up, past the keys of the screen: four properties of `spec-property` and `slow-property` fail it.
- The sixth joins the checks of lengths in `verify` with `and`, and takes a signature of a message of another length: P20 of [spec.md](spec.md).
- Of the six without an answer, two in `merkle` never end, two make every randomizer of the search 0, and two rebuild the top tree in `sign` as a lower tree, `2^20` one-time keys. The first four fail a property of the search within ten cases; the last two were not run through the drivers.
- A sample of eight that the screen told apart only at an edge was run through `spec-property`: each that changes an answer failed it.

## The verifier, by operator and number

`evm/src/LeanSphincs.sol` is unrolled, so of the lines whose pattern, the line with its numbers taken out, repeats inside a function, the first and the last were changed: 95 lines.
`add` and `sub` exchanged, and `shl` and `shr`, and `lt` and `gt`; `and` made `or`, `or` made `xor`, `xor` made `or`, `eq` made `lt`; an `iszero` left out; each number one up and one down.
474 mutants, each built with `forge build`.
The screen ran each in the execution specs on 139 calls, and compared the status, the output, the gas and the hash inputs with those of the verifier. The 19 faults of the verifier in [evm.md](evm.md) were each told apart by it.

| Screen | Mutants |
| --- | --- |
| an answer differs | 397 |
| the hash inputs differ, and no answer | 10 |
| the gas differs, and nothing else | 15 |
| the same | 52 |

- 49 of the 52 are the same function at these sizes, by reading: among them, 22 make `or` a `xor` of words with no bit in common.
- Two of the other three are V20 and V21 of [evm.md](evm.md), each a shift of the check of the bytes that must be zero one bit too long. The third reads the last bit of the message into that check: `evm-property` and `forge test` fail it.
- Of the 15 whose gas alone differs, two were run: each makes an `or` an `xor` and costs 6 or 9 gas more. `forge test` passes both, and `evm-property` fails each in four properties, every one on the gas of `evm/gas.json`.
- A sample of eight of the 407 told apart by an answer or by the hash inputs was run through `evm-property` and `forge test`, and each failed both.

## The specification, by operator and number

`formal/Scheme/Spec.lean` from `def N` to the end of `verify`: `+` and `-` exchanged, and `<` and `≤`, and `≠` and `=`; `*` made `+`, `/` made `*`, `%` made `/`, `^` made `*`, `==` made `!=`, `∨` made `∧`; `take` and `drop` exchanged; the `reverse` of `be` left out; each number one up and one down.
437 mutants on 181 lines.
The screen ran each in the model, the calls of the permutation counted, and compared each answer and its number of calls with those of the clean specification.

| Screen | Mutants |
| --- | --- |
| does not build | 12 |
| an answer differs | 397 |
| a number of calls differs, and no answer | 4 |
| a constant differs, and nothing else | 11 |
| the same | 10 |
| no answer in 600 s | 3 |

- The 11 constants are `ATTEMPTS`, `Profile.b` and `Profile.limit`, each one up or down, and `3 ^ 32` for `2 ^ 32`. `the parameters of the specification are those of sphincs.py` and `the two profiles` fail each.
- Of the four whose calls alone differ, two hash a part of another length in `verify` before they refuse it, and `a part of another length is refused before any call` fails each; one is L9; one makes 243 one-time keys for 32, and `a whole signature` fails it on the count of calls.
- Of the ten with the same answers, six are the same function, by reading, and one is L14.
- Three change key generation at heights 19 and 20 alone, past the heights 0 to 7 that a property makes: `b ≤ 20`, `b < 21` and `b < 19` in its test for the surrogates. Every driver passes them. `lake build Proof.Spec.LiftSpec` fails each.
- The three without an answer make the specification build a FORS tree of `3^10` leaves, or the top tree as a lower one; `LiftSpec` fails each.
- A sample of eight of the 397 was run through `spec-property` and `LiftSpec`: `spec-property` failed each.

After the properties of this branch, the sweep leaves the three keygen changes at heights 19 and 20, which `LiftSpec` catches, and the three mutants that do not finish in 600 s.

## Swaps

A slip of another kind passes a value where another belongs.
Every line of code of `sphincs.py` was changed so: two positional arguments of a call exchanged; the operands of `+`, `-`, `<<`, `>>`, `%`, `//` and `**` exchanged, and the sides of a comparison; two elements of a tuple exchanged; a name given as an argument replaced by each other name of the same function that holds a number, or bytes.
1,322 mutants.

| Screen | Mutants |
| --- | --- |
| an answer differs | 1,275 |
| the same answers | 34 |
| no answer in 120 s | 13 |

- 30 of the 34 exchange the operands of `+` on numbers, or the sides of `==`, `!=` or `is`; two exchange the elements of a tuple of equal values.
- Two exchange `pk` and `m` in the check of lengths of `verify`, since `2 * N` and `MSG_LEN` are both 40: one is P20 for its answers, the other P21.
- The 13 without an answer make a search run its `2^32` attempts, or a chain as many steps as the number of its tree.
- A sample of six of the 1,275 was run through `spec-property` and `evm-property`, and each failed both.

The verifier was swept the same way: the two arguments of `sub`, `shl`, `shr`, `lt`, `byte`, `mstore` and `keccak256`, and two of the three of `calldatacopy`, exchanged; 126 mutants.
The screen told each apart.
A sample of six was run through `evm-property` and `forge test`. `evm-property` failed each; `forge test` passes one, `tree := shr(tree, 20)` where the top layer begins, which signs the top layer at a wrong address below the top leaf 5, and `evm-property` fails it in eight properties.
