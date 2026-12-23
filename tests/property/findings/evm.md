# The EVM verifier: property tests

Driver `Property/Evm.lean`, with `Property/Evm/Call.lean` and `Property/Evm/Game.lean`; oracles `oracle/evm.py` and `oracle/signer.py`.

    cd tests/property
    lake exe evm-property 300
    MADHOUSE=1 HEDGEHOG_ONLY=signed lake exe evm-property 100

The verifier is `evm/bytecode/leansphincs.hex` at `395169f`: 10,362 bytes of runtime code, which geas v0.3.3 assembles from `evm/asm/main.eas` and `make -C evm check` holds to it.
It runs in the Python execution specs (`ethereum-execution` 2.20.0, Prague, the rules of `evm/foundry.toml`), which give the status, the output, the gas of the frame and, by a patch of the `KECCAK256` instruction, every hash input.
The gas that Foundry measures is that of the frame plus 145, the call from its test contract: with that added, the execution specs give the gas that `forge test -vv` prints for each of the ten accepted vectors, 80,783 to 80,861, to the unit.

Up to `27c690a` the verifier was Yul that `evm/gen.py` wrote into `evm/src/LeanSphincs.sol`, and `evm/gas.json` held a model of its gas.
Pull request #120 replaced it with the Geas verifier, and #128 and #138 made that one take a single encoding of a call.
"What was tested", finding 3 and the faults G1 to G18 are of the Geas verifier.
Findings 1 and 2, the faults V1 to V21 and the section on pull request #26 are of the generated verifier, and stand as they were written.

## What was tested

| Property | Against | Cases | Result |
| --- | --- | --- | --- |
| the vectors of the Foundry test, and the gas that the README records | the 10 accepted and 27 refused vectors of `evm/test/LeanSphincs.t.sol`, `Spec.verify`; `CALLDATA` of `scripts/scheme.py`; the measured range of `README.md`, the bound of the Foundry test | 37 | pass |
| the digit sum of the verifier, on a code in the place of a hash | the sum digit by digit | 100 | pass |
| a selector one bit away, and a call with value, revert | a revert | 100 | pass |
| each bit of the selector and of the head, flipped alone, reverts | `decode`; a revert, before any hash | 1, of 1,568 calls | pass |
| the same bits, flipped in more than one word of the head, revert | `decode`; a revert, before any hash | 100 | pass |
| the verifier answers as the specification, hash by hash | `Spec.verify` over Keccak-f[1600], `sphincs.verify`, the one encoding that the verifier takes, the bound | 100 | pass |
| bytes of padding, set in more than one place, revert | a revert, before any hash | 25 | pass |
| each bit of padding, set alone, reverts | a revert, before any hash | 25 | pass |
| a signature at a counter of `2^16` or more is accepted | `Spec.verify`, `sphincs.verify`, the bound | 25 | pass |
| a signature whose arguments lie elsewhere reverts | a revert, before any hash | 25 | pass |
| a root one bit from the key's is refused | `Spec.verify`, `sphincs.verify` | 100 | pass |
| a refused call uses no more gas than the bound of the Foundry test | 81,200 | 100 | pass |
| a refused call runs no more hashes than a verification | 900 | 100 | pass |
| the gas of a frame is the most of its stage, less what its digest and digits save | a model of the gas of each stage, and the bound of 80,968 | 100 | pass |
| a call answers on the gas that it uses, and runs out on any less | frames with the gas of the call, more and less | 25 | pass |
| the gas of the vectors of the Foundry test, of the frame alone | 80,638 to 80,716, 23,237 and 188 | 1 | pass |
| what the keys have signed is what the three verifiers take | a model of the signatures made (`Property/Evm/Game.lean`) | 1 script, 20 random sequences | pass |

The rows are of a run of 100 cases on 2026-12-23, and of 20 random sequences of the scenario run apart; the properties that run 25 make a signature each for a call that the fourth does not draw.
"The fourth property" below is `the verifier answers as the specification, hash by hash`.
The three properties of the gas of a frame are in `Property/Evm/Gas.lean`; they were added at `5b2293d`, and [contract.md](contract.md) has their numbers, the model and the faults G20 to G22.

The verifier takes one encoding of a call: the selector of `verify(bytes,bytes,bytes)`, the offsets `0x60`, `0xc0` and `0x120`, the lengths 40, 40 and 6,772, every byte of padding zero, 7,108 bytes in all, and no value.
It reverts on any other before it hashes, and after that it does not revert: a signature refused at a digit sum or at the root returns false.
`decode` of `Property/Evm/Call.lean` is that rule, and the model of every property: call data that it does not decode must revert with no call of Keccak-256, and call data that it decodes must return what `Spec.verify` answers, on the hash inputs of the specification.

The fourth property draws a key, a message, a change and an encoding:

- keys that keep `2^b` top leaves from any offset, so the top leaf takes any of its 20 bits;
- a signature as signed, signed again at another counter, signed at a digit sum of 374 or 376, with a counter replaced, made for a root one bit away, with a bit flipped in any field, with two parts exchanged, for another message or key, shorter or longer;
- the encoding of `abi.encodeCall`, and eight others: a byte of padding set after the key, the message or the signature; the arguments in another order, or behind bytes, each offset pointing at its own; bytes after the end; less padding; another length word; another offset word; call data cut short or longer by zero bytes; another selector.
  The other length words are also drawn at 0, 1, one byte either side, the padded length and `2^64`; the other offset words at 0, 1, each of the three offsets and one byte either side, the end of the body, `2^64` and `2^255`.

Half the cases pair a signature that would be accepted with one of the eight, since the ABI decodes several of them to the same arguments, and the verifier must revert all the same.

Eight properties make the calls that it does not:

- It sets one byte of padding, in one place. `bytes of padding, set in more than one place` sets up to four after the key, the message or the signature, one after each, or the same bytes after the key and after the message: the verifier takes the `or` of the three paddings, and the same bytes would cancel in an exclusive or. It reads each padding as a word shifted to its last byte, 24 bytes after the key and the message and 12 after the signature, so every case also sets the same bytes after each two of the three, counted from the end of the padding.
- Both set whole bytes of any value. `each bit of padding, set alone` sets one bit alone after each of the three: the first after the part, the last of the word, and one drawn at random. The verifier reads a padding as one word, shifted to its last byte: a shift one bit too long leaves out the last bit, and shows on that bit alone.
- It signs a layer again at the second or third counter, which is a few hundred. `a signature at a counter of 2^16 or more` signs it at the first counter from a start up to `2^32 - 2^15`: no signer returns such a counter, and the verifier must take it.
- It puts at most 80 bytes before the arguments, or another order alone. `a signature whose arguments lie elsewhere` puts the three in each of the five other orders, at the canonical length of 7,108 bytes, and behind 96 to 2,079 bytes in any order: the ABI decodes each to the arguments of a valid call, and the verifier must revert.
- It draws whole selectors and calls statically. `a selector one bit away, and a call with value` flips each bit of the selector of a valid call, and sends 1 wei or more with it.
- It puts another value in a given word of the head once in some fifty cases, and that value is small, random, or `2^64` or `2^255`. `each bit of the selector and of the head, flipped alone` flips every bit of the selector and of the six words of the head of a valid call, one at a time and in every run: 1,568 calls, each of which `decode` refuses and the verifier must revert before it hashes. A verifier that compares a word in a part of its bits answers the others as the valid call.
- It changes one word of the head, or moves the arguments, which changes the three offsets by different bits. `the same bits, flipped in more than one word of the head` flips one to four bits, half of them in the last two bytes where the canonical values have theirs, in each two of the six words and in a drawn set of them: the verifier joins what each word differs by with an `or`, and the same difference in two words would cancel in an exclusive or.
- No signature has a digit sum far from the target. For `the digit sum of the verifier` the oracle answers the encoding hash of the bottom layer with a code of its choice: one whose digits sum to the target goes on to the chains, and any other is refused there, after 190 hashes. The codes sum to 119 and 247, which are the target less 256 and less 128, to 374 and 376, to 0 and to 600.

The scenario (`Property/Evm/Game.lean`) keeps a state: the signatures that keys have made, and for each one-time key the signatures it made.
A one-time key can sign the same value at more than one counter, and each of those fits any signature that passes through its place.

- Its commands sign a message, sign a layer of a signature again at another counter, put a signature together from parts of two, and flip a bit.
- After each, the specification, `sphincs.py` and the verifier must all answer as the model does.
- `scenarioFrom` of lean-hedgehog runs them: the script once, or random sequences of 1 to 12 commands with `MADHOUSE=1`.
- A verifier keeps no state, so the scenario reaches no rule that the fourth property cannot. It reaches signatures that no signer returned and that are valid, which the fourth property does not make.

On 100 cases the verifier answered as the specification on every call in the canonical encoding, and reverted on every other.
On every call that it did not revert, the inputs of its KECCAK256 instructions were the inputs of the specification's Keccak-256, in the same order, and no other: 190, 422 or 654 on a signature refused at a digit sum, 900 on one that reaches the root.
On every call that it reverted it ran no hash.
No call used more gas than 81,200, the bound under which the Foundry test holds an accepted vector; the frame of a call refused at the digit sum of the bottom, the middle or the top layer used 23,237, 41,961 or 60,524 on the refused vectors of that test.

The repository no longer commits a model of the gas, and `README.md` gives the range of the ten vectors as measured.
The gas of an accepted call is not held to a formula here.

## Findings

### 1. A refused call could cost more than the worst case that the repository stated

Fixed upstream. Pull request #67, opened on 2026-12-10 while this suite was being written, states the same. It was merged that day as `28e21de`: `wots` now returns false before any chain when the digit sum is not the target. This section describes `main` at `1758c48`, the commit before; what the suite says of the fix is at its end.

- Where: `evm/gen.py`, the assembly function `wots`, and the three places that stated the bound:
  - `README.md`: "EVM execution | ≤ 82,988 gas (warm call; +2,500 cold; 812 Keccak-256 calls)";
  - `scripts/scheme.py`, `execution_gas`: "The exact worst-case gas of one verification", printed as "execution at most 82,988 gas";
  - `evm/gas.json`: `"execution_gas": 82988`, `"hash_calls": 812`.
- `wots` computed the digits and their sum, ran the 36 chains, and returned the leaf with a flag; the main body looked at the flag after the call. The docstring of `evm/gen.py` said so: "it runs the chains either way".
- A layer whose digits sum to `s` ran `540 - s` chain steps. At the target that is 200. Below the target it is more, up to 540.
- So a call refused at the top layer, whose digits summed to less than about 289, cost more than any accepted call. The digits of a wrong counter are 36 uniform digits: their sum is 270 on average.
- The specification refuses such a signature before the chains: `wotsPkFromSig` returns `none` when the sum is not the target.

Counterexample, shrunk: the key of the seed `00 … 00` at `b = 4`, the message `00 07 0e … f5`, the signature of `sphincs.py` with the top bit of the counter of its top layer flipped (`000003f2` becomes `010003f2`): 883 hashes and 85,312 gas.

A run prints the counterexample that it shrinks to, and that is not the same one on every run. With the verifier of `1758c48` and its `evm/gas.json` put back, these two are printed again:

    git checkout 1758c48 -- evm/src/LeanSphincs.sol evm/gas.json
    (cd evm && forge build)
    cd tests/property
    HEDGEHOG_ONLY="more hashes" HEDGEHOG_RECHECK="0 2586252996663151575 7092336639871011191" lake exe evm-property
    HEDGEHOG_ONLY="more gas" HEDGEHOG_RECHECK="1 15587781341457288963 18157519092087365639" lake exe evm-property
    cd ../..
    git checkout HEAD -- evm/src/LeanSphincs.sol evm/gas.json
    (cd evm && forge build)

    ✗ a refused call runs no more hashes than a verification failed after 1 test and 6 shrinks.
        m 00070e15 … eef5, the counter of layer 2 is 010003f2
        the specification refuses it after 605 calls of the permutation
        the call runs 883 hashes, and a verification is 812
    ✗ a refused call uses no more gas than the recorded bound failed after 1 test and 5 shrinks.
        m 02091017 … f0f7, the counter of layer 2 is 01001315
        the specification refuses it after 605 calls of the permutation
        the call uses 83882 gas, and the bound is 82988

Measured at `1758c48` on twelve signatures of three keys, each with one bit flipped (1,872 calls; the honest ones used 81,844 to 82,039 gas):

| Bit flipped in | Calls | Over 82,988 gas | Most gas |
| --- | --- | --- | --- |
| the counter of the top layer | 386 | 272 (70%) | 89,540 |
| a chain value of the middle layer | 108 | 77 (71%) | 87,495 |
| a sibling of the middle layer | 11 | 10 | 87,576 |
| the counter of the bottom or the middle layer | 770 | 0 | 70,523 |
| a chain value or a sibling of the top layer | 128 | 0 | 82,039 |
| the randomizer, FORS, the bottom layer | 469 | 0 | 68,944 |

A change below the top layer changes what the top layer signs, and so its digits.

Larger figures, by hand, at `1758c48` (`oracle/evm.py`, `call`):

| Call | Gas | Hashes |
| --- | --- | --- |
| an honest signature | 81,961 | 812 |
| the same, the counter of the top layer replaced by one of `2^21` tried, digit sum 134 | 93,012 | 1,000 |
| no key: random bytes, the counters of the two lower layers ground to the target, the top one to a digit sum of 142 | 92,507 | 992 |
| the bound of the README | 82,988 | 812 |

The second row needs a signature and `2^21` hashes; the third needs nothing but `2^21` hashes three times.
All digits zero would have been 1,134 hashes and about 104,000 gas; no counter of 32 bits is likely to give it.

What it touched: a caller that gave the verifier a gas limit taken from the bound, or a tool that priced a call by it, was right for every accepted signature, and wrong for seven in ten of those refused at the counter of the top layer.
The answer of the verifier was the specification's in every case here.

History, read on 2026-12-10 and 2026-12-11:

- Pull request #24 moved the check after the chains, so that only the main body halts, and said: "A signature refused for its digit sum now costs the chains of its layer". The bound then was "≤ 82,109", the largest of 1,000 signatures.
- Issue #59 showed that figure was no bound and gave a formula over the digits. It set aside "the early `return false`s, which only make a call cheaper". Its two measured calls have all three sums at the target.
- Pull request #62 put the formula in `evm/gen.py`, which said "every non-early-exit call has constant cost plus a per-digit branch cost" and maximised "over all valid WOTS+C digit vectors summing to T". `README.md` and `scripts/scheme.py` then dropped the condition.
- Pull request #67 returns false inside `wots`, before the chains, and reorders it so that an accepted call costs 36 gas less. `evm/gas.json` records 82,952, and `README.md` says "any input". `evm/gen.py --measure` now measures, on each layer, a signature that carries the least-sum counter of `2^16`, and requires the refused call under the bound.

Two ways out were open:

- Say it: the bound is for a call whose digit sums are the target, and a refused call is bounded by 1,134 hashes.
- Or leave the layer when the sum is wrong. One line in `wots`, after the sum is computed, did it:

      if iszero(ok) { leave }

  With that line at `1758c48` (11,597 bytes of runtime code) the 35 Foundry tests passed, this suite passed, the counterexample above used 61,776 gas and 593 hashes, and each of the nine accepted vectors used 87 gas more: the bound would have been 83,075.

Upstream took the second, with a `return` in the place of `leave`.

The Geas verifier of pull request #26 (`evm/geas/LeanSphincs.bin` at `2dc93d8`) stops before the chains: a call refused at the top layer uses 52,466 gas and 593 hashes there.

On `28e21de` the suite says:

- On `27c690a` the suite passes at 100 cases in every property; the long runs were not repeated after #90.
- Both properties of this finding pass at 300 cases.
- The counterexample above uses 61,522 gas and 593 hashes; the honest signature it was made from uses 81,786, which is 36 less than before.
- Of 400 more calls, measured on 2026-12-11, the most used 82,044 gas. One refused at a digit sum used 23,759 at the bottom layer, which is the figure of `execution_gas_of_invalid_digit_sums` in `evm/gas.json`, up to 42,761 at the middle layer and up to 61,659 at the top one.
- With the chains of a refused layer put back, the driver fails: V9 of the seeded faults.

### 2. The Foundry test does not vary the encoding of a call

Fixed upstream. Pull request #72 was merged on 2026-12-11 as `f3b25a4`: each valid vector of the Foundry test is now also sent with the signature 32 bytes further on, with a padding byte set, and with a byte after the padding. This section describes the test before it, at `2996a48`; this branch is past it.

`evm/test/LeanSphincs.t.sol` calls the verifier with `abi.encodeCall`, and then flips every bit of the four words of the key and the message, a bit of every byte of the signature, and every bit of each counter; it sets the bytes that must be zero, and declares or encodes a signature one byte shorter or longer.
The offset word is always `0xa0`, the padding always 18 zero bytes, and nothing follows it.

Three verifiers that read the call data wrongly pass all 36 tests (`forge test`), and each fails here within 100 cases:

| Fault put in `evm/src/LeanSphincs.sol` | `forge test` | `evm-property` |
| --- | --- | --- |
| the offset word is ignored: the signature is read at byte 196 | 36 pass | fails: bytes between the head and the signature |
| a padding byte that is not zero is refused | 36 pass | fails: a padding byte set |
| call data longer than 5,860 bytes reverts | 36 pass | fails: bytes after the signature |

The verifier of the repository does none of this: it reads the signature where the offset word says, and ignores what it does not read, as the ABI decoder of Solidity does.
`evm/gen.py` says that "a key and a message have one encoding" and that "bad calldata reverts"; it does not say which of these three calls is bad call data, and the tests take either answer.
A test for each: a valid call with 32 bytes between the head and the signature and the offset `0xc0`; one with a padding byte set; one with a byte after the padding.
The open pull request #26 has the first of the three for its Geas verifier, compared with this one (`test_geas_noncanonical_offset`); `main` has none.
Pull request #72 added the three to `check()` of `evm/gen.py`. On `f3b25a4` each of the three verifiers fails ten of the 36 tests, the ten of valid signatures.

### 3. The Foundry test of the Geas verifier passes nine wrong verifiers

Finding 12 of the README. Found on 2026-12-23, at `395169f`, with five of the nine; it stands there.
A hole of the test, of the kind of finding 2: the verifier of the repository has none of these faults.

`evm/test/LeanSphincs.t.sol` has 41 tests at `395169f`.
Of the checks at the entry of `evm/asm/main.eas`, it sets the first and the last byte of each padding to 1, one byte at a time; flips the low bit of the first byte of the selector and of the last byte of each offset word; sends other lengths, encoded again or declared one byte either side; and sends 1 wei.
Its vectors refused at a digit sum have sums of 374 and 376.

Nine wrong verifiers pass the 41 tests.
Each is one change of `evm/asm/main.eas` in a clean export of `395169f`, the bytecode made again by `make build` with geas v0.3.3, and its hash set in `evm/src/LeanSphincs.sol`.
`make -C evm test`, `scripts/check.py` and the unit tests pass each, which is all that the job `EVM and Python` of the workflow runs; for G3 the stack comments of its two lines are changed with them.

| | Fault | Takes | `evm-property` fails |
| --- | --- | --- | --- |
| G1 | the three paddings are joined by an exclusive or, not an `or` | a call with the same bytes set after the key and after the message | bytes of padding, set in more than one place, revert |
| G3 | the digit sum is kept in one byte and compared with 119 | a one-time signature whose digits sum to 119, the target less 256 | the digit sum of the verifier, on a code in the place of a hash |
| G5 | the lowest bit of the selector is not compared | a call at the selector `de8f50a0` | a selector one bit away, and a call with value, revert; each bit of the selector and of the head, flipped alone, reverts |
| G11 | the offset of the message is compared in its low two bytes | an offset word of the message with any higher bit set | each bit of the selector and of the head, flipped alone, reverts: 240 bits of the offset of the message |
| G12 | the length of the signature is compared in its low two bytes | a length word of the signature with any higher bit set | the same: 240 bits of the length of the signature |
| G15 | the padding after the signature is joined by an exclusive or | a call with the same bytes at the end of the padding after the signature and after the key or the message | bytes of padding, set in more than one place, revert |
| G16 | the six words of the head are joined by an exclusive or | a call with the same bits flipped in two words of the head | the same bits, flipped in more than one word of the head, revert |
| G17 | the highest bit of the length of the message is not compared | a length word of the message with its top bit set | each bit of the selector and of the head, flipped alone, reverts: bit 0 of the length of the message |
| G18 | the offset of the signature is joined by an exclusive or | a call with the same bits flipped in the offset of the signature and in the offset of the key or of the message | the same bits, flipped in more than one word of the head, revert |

- G1: the test sets one byte of padding at a time, and the three paddings never together.
- G3: one counter in 1.3 * 10^11 gives digits that sum to 119, so a search of `2^32` counters finds one with a chance of one in 30, and no signature of a signer shows it.
- G5: the test flips one bit of the selector, the low bit of its first byte.
- G11, G12 and G17: the other head words of the test are a low bit flipped, a length one byte either side or encoded again, zero, `0x140` and the largest word. No call has a head word that differs from the canonical one in a high bit alone.
- G15, G16 and G18: the test changes one padding or one word of the head in a call, never two by the same bits.
- G1, G3 and G5 failed a property when they were seeded. G11 and G12 did not fail one on the call that they change: the other head words of this suite were small, random, or at `2^64` and `2^255`, and the two failed only `the vectors of the Foundry test, and the gas that the README records`, by 6 gas of changed code. Run as another bytecode, where that range is not asked, each passed the eleven properties at 100 cases.
- `each bit of the selector and of the head, flipped alone` and `the same bits, flipped in more than one word of the head` were added for them, and `bytes of padding, set in more than one place` now sets the same bytes after each two of the three arguments. G15 to G18 were seeded with those, one for each kind of call that they add. "The suite at `661f888`" below has what the suite did with the four before.
- With G11 the verifier answers `true` to a valid call whose offset word of the message is `0x100c0`, with G16 to one whose offsets of the key and of the message are `0x61` and `0xc1`, with G1 to one with the same byte set after the key and after the message, and with G5 to one at the selector `de8f50a0`. The verifier of the repository reverts on each.
- A test for each, on a valid call: the same byte set after each two of the three arguments, counted from the end of the padding; each bit of the selector and of the six head words flipped alone, 1,568 calls; the same bit flipped in each two of the head words. For G3, a hash input is needed that no search gives quickly: the property here puts a code in the place of the encoding hash, which a test in Solidity cannot.
- The open pull request #154 proves the committed runtime against `Spec.verify`, the decoding of a call included. The nine were not run against it.

## Seeded faults

### In `evm/asm/main.eas`

Each fault was put alone in `evm/asm/main.eas` at `395169f` on 2026-12-23, the bytecode assembled again with geas v0.3.3, and its hash set in `evm/src/LeanSphincs.sol`, as `make build` asks of a change of the verifier.
`forge test`, 41 tests, ran on that tree, and `evm-property` at 50 cases with that bytecode in the repository's place: every property but the scenario, with no shrinking.

| | Fault | `forge test` | `evm-property`, 50 cases |
| --- | --- | --- | --- |
| G1 | the three paddings are joined by an exclusive or, not an `or` | 41 pass | fails: bytes of padding, set in more than one place, revert |
| G2 | the last bit of each padding is not read: a shift one bit longer | 1 fails | fails: each bit of padding, set alone, reverts |
| G3 | the digit sum is kept in one byte and compared with 119 | 41 pass | fails: the digit sum of the verifier, on a code in the place of a hash |
| G4 | a call with value is taken | 1 fails | fails: a selector one bit away, and a call with value, revert |
| G5 | the lowest bit of the selector is not compared | 41 pass | fails: a selector one bit away, and a call with value, revert |
| G6 | the two high bytes of a counter are read as zero | 10 fail | fails: the vectors; a signature at a counter of `2^16` or more is accepted; the two on a refused call |
| G7 | the last byte of the root is not compared | 1 fails | fails: the vectors; a root one bit from the key's is refused; the fourth property, at its 45th case |
| G8 | the length of the call data is not read | 2 fail | fails: the fourth property; the gas of the vectors |
| G9 | the offset of the signature is not read | 1 fails | fails: the fourth property, at its 23rd case; the gas of the vectors |
| G10 | the length of the key is not read | 1 fails | fails: the fourth property, at its 43rd case; the gas of the vectors |
| G11 | the offset of the message is compared in its low two bytes | 41 pass | failed the gas of the vectors alone; fails: each bit of the selector and of the head, flipped alone, reverts |
| G12 | the length of the signature is compared in its low two bytes | 41 pass | failed the gas of the vectors alone; fails: each bit of the selector and of the head, flipped alone, reverts |
| G13 | a digit sum above the target is taken | 3 fail | fails: the vectors; the digit sum of the verifier; the fourth property, at its 26th case |
| G14 | the padding after the signature is not read | 1 fails | fails: the fourth property; the two properties on the padding; the gas of the vectors |
| G15 | the padding after the signature is joined by an exclusive or | 41 pass | fails: bytes of padding, set in more than one place, revert |
| G16 | the six words of the head are joined by an exclusive or | 41 pass | fails: the same bits, flipped in more than one word of the head, revert |
| G17 | the highest bit of the length of the message is not compared | 41 pass | fails: each bit of the selector and of the head, flipped alone, reverts |
| G18 | the offset of the signature is joined by an exclusive or | 41 pass | fails: the same bits, flipped in more than one word of the head, revert |

- G1, G3, G5, G11, G12 and G15 to G18 pass the 41 tests: finding 3.
- "The gas of the vectors" is `the vectors of the Foundry test, and the gas that the README records`, which holds the least and the most gas of the ten accepted vectors to the range of `README.md`. It fails any change of the code that changes that gas, G8 to G12 and G14 among them, and says nothing of the call that the fault changes.
- G11 and G12 changed no call that a property made: no head word was drawn with a high bit alone set. They were the two of the fourteen that the generated properties missed, and the two properties on the head were written for them.
- G9 and G10 fail the fourth property on one draw each, another offset word of the signature and another length word of the key. A case draws another word of a given one of the six about once in 55, so a run of 100 cases misses such a fault about once in six; they failed at the 23rd and the 43rd case.
- G6 and G7 are V8 and V7 of the generated verifier below, and G1, G3, G4, G5 and G13 are V13, V18, V17, V19 and V3.
- The rows of G15 to G18, and the second half of those of G11 and G12, are of the runs below.

The two properties on the head and the two on the padding ran at their default counts on the seeded bytecodes, each in the repository's place, where neither the gas nor the hashes before a revert are asked:

| Property | Fails | Passes |
| --- | --- | --- |
| each bit of the selector and of the head, flipped alone, reverts | G5, bit 31 of the selector; G9, the 256 bits of the offset of the signature; G10, the 256 of the length of the key; G11, 240 bits of the offset of the message; G12, 240 of the length of the signature; G17, bit 0 of the length of the message | G1, G2, G8, G14, G15, G16, G18 |
| the same bits, flipped in more than one word of the head, revert | G16 and G18, each at its 1st case | G1, G2, G5, G8 to G12, G14, G15, G17 |
| bytes of padding, set in more than one place, revert | G1, G14 and G15, each at its 1st case | G2, G11, G12, G16, G17, G18 |
| each bit of padding, set alone, reverts | G2, G14 | G1, G11, G12, G15 to G18 |

- On each bit that a wrong verifier takes it answers `true` after 900 hashes, as on the valid call: "240 bits of the offset of the message, from bit 0 to bit 239: ok true after 900 hashes on the first".
- G15 fails on the same bytes at the end of the padding after the key and after the signature; G16 on the same bits in the offsets of the key and of the message; G18 on bit 255 in the offsets of the key and of the signature.
- G8, the length of the call data, is no word of the head: the fourth property fails it.

The suite at `661f888`, before those properties, ran on G15 to G18 as another bytecode, its eleven properties at 100 cases; `661f888` is the commit `tests: record the suite on main after the Geas verifier` of this branch:

- G15, G17 and G18 pass the eleven.
- G16 fails `a signature whose arguments lie elsewhere reverts`, at its 8th case of 25, and passes the ten others. That case puts the key and the message in each other's place with nothing before them, so the two offsets differ from the canonical ones by the same `0xa0`: one case in twelve, which a run of 25 draws nearly nine times in ten.
- In the run of G17 `a signature at a counter of 2^16 or more is accepted` failed on an error of the oracle and not on the verifier: the start that it drew for the counter was `0xffffdf2a`, and the search for a digit sum of 375 ran past `2^32`. From the highest start that it drew, `2^32 - 2^13`, the search runs past `2^32` about once in sixty, and over all its starts about once in 8,000 cases. `genHighStart` now stays `2^15` below `2^32`, and the property passes G17.

Two earlier bytecodes of the Geas verifier ran in its place too, at 50 cases (`LEANSPHINCS_VERIFIER_RUNTIME`).
That of #120 (`99e1585`, 10,490 bytes) takes bytes after the end of a call, which #128 made a revert, and that of #128 (`5e06f77`, 10,487 bytes) answers a call that another offset word of the message makes of other lengths, which #138 made a revert.
The fourth property fails each, at its 10th and at its 6th case, and the ten other properties pass both.

### In the generated verifier

The faults V1 to V21 are of the Yul verifier of `evm/src/LeanSphincs.sol`, which #120 removed, and the tables stand as they were written.

Each fault was put in `evm/src/LeanSphincs.sol` at `28e21de` alone, built with `forge`, and run in the verifier's place (`LEANSPHINCS_VERIFIER_RUNTIME`).
The verifier is the same at `2996a48`, where the Foundry test has one vector more (pull request #73): the column of `forge test` is of that tree, and the two columns after it are of `28e21de`, but for V12.
This branch is on `e9adf0e`, where the verifier is the same and the Foundry test makes each valid call in three more encodings (pull request #72): since then V1, V10 and V11 fail ten of the 36 tests each. The other rows were not run again there.

| | Fault | `forge test` | `evm-property`, 100 cases | The scenario, 15 random sequences |
| --- | --- | --- | --- | --- |
| V1 | the offset word is ignored: the signature is read at byte 196 | 36 pass | fails: the verifier answers as the specification | passes |
| V2 | the low bytes of `m1` are not checked | 10 fail | fails: the verifier answers as the specification | passes |
| V3 | a digit sum above the target is taken | 3 fail | fails: the vectors; the verifier answers as the specification | passes |
| V4 | the top level of the top tree takes the value on the left always | 3 fail | fails: the vectors; the verifier answers as the specification | fails |
| V5 | a longer signature is taken | 10 fail | fails: the verifier answers as the specification | passes |
| V6 | the digit sum of layer 1 is not checked | 2 fail | fails: the vectors; the verifier answers as the specification | passes |
| V7 | the last byte of the root is not compared | 1 fails | fails: the vectors; a root one bit from the key's is refused | passes |
| V8 | the two high bytes of a counter are read as zero | 10 fail | fails: a refused call runs no more hashes than a verification | fails |
| V9 | the chains of a refused layer run before it stops: the verifier of `1758c48` | 36 pass | fails: the verifier answers as the specification | passes |
| V10 | a padding byte that is not zero is refused | 36 pass | fails: the verifier answers as the specification | passes |
| V11 | call data longer than 5,860 bytes reverts | 36 pass | fails: the verifier answers as the specification | passes |
| V12 | the two high bytes of a counter are read in each other's place | 1 fails; 35 passed at `28e21de` | fails: the vectors; the fourth property passed a run of 100 cases and failed one of 300 | not run |

- "The vectors" is the property that runs the vectors of the Foundry test again, so it fails where an accepted or a refused vector of `forge test` does. The generated properties caught each fault on their own.
- V1, V10 and V11 are finding 2.
- V9 is finding 1 put back: on a signature refused at the bottom layer the verifier hashes 381 inputs, and the specification 179. `forge test` passes it; pull request #67 says that `evm/gen.py --measure` now refuses it.
- V8 passed one run of four at 100 cases. A signer's counter has no high byte set, so the fault shows only on a counter changed there, which the fourth property draws in about one case of a hundred: it failed in the three other runs, after 85, 7 and 86 cases. The property that flips a bit of the top counter fails on its first case in each of those three, and now runs on another bytecode as well as on the verifier.
- V12 is the fault of pull request #73, which added the vector that fails on it (`python_counter_fedcc3cc`); before it the 35 tests passed, the flipped bits of the counters included, since such a verifier still refuses.
  Here the fourth property compares the inputs of the hashes, so one flipped bit of a high byte of a counter shows it: a run of 300 cases failed at its 48th, shrunk to bit 0 of byte 3186 of the signature, "the verifier hashes other inputs than the specification: its 179 against 179".
  It draws such a bit in one case of 52, so a run of 100 cases holds one in about six runs of seven; one run of 100 passed.
- At `1758c48`, a first run at 100 cases, before the generator paired a signature with an odd encoding, missed V2: a byte that must be zero shows only on a signature that would be accepted, and the two were drawn apart, together in one case of a hundred.
- In that run V7 was caught by the upstream vector alone. The property on the root was added for it.
- The scenario caught V4 and V8 here, and V8 alone in the run at `1758c48`: its sequences are random. It calls in the canonical encoding and makes no signature off its digit sum.
- `a signature at a counter of 2^16 or more is accepted`, added since, fails on its first case on V8 and on V12: neither is left to the draw of a bit.

Seven more, each on a call that the properties above did not make. They were put in the verifier at `2996a48`; the last column is the property that fails, which it did within five cases.

| | Fault | `forge test` | `evm-property`, 100 cases |
| --- | --- | --- | --- |
| V13 | the bytes that must be zero are checked by the exclusive or of the two words, not their `or` | 36 pass | bytes that must be zero, set in more than one place, are refused |
| V14 | a counter of the top layer with one of its two high bytes set is refused | 36 pass | a signature at a counter of `2^16` or more is accepted |
| V15 | an offset word above 255 reverts | 36 pass | a signature at an offset of 256 or more is accepted |
| V16 | the addresses keep the bytes after `P`: `tail` is `shl(64, P)` | 36 pass | bytes that must be zero, set in more than one place, are refused |
| V17 | a call with value is taken: `verify` is `payable` | 36 pass | a selector one bit away, and a call with value, revert |
| V18 | the digit sum is kept in one byte and compared with 84 | 36 pass | the digit sum of the verifier, on a code in the place of a hash |
| V19 | the lowest bit of the selector is not compared: five bytes of the bytecode | not run | a selector one bit away, and a call with value, revert |

- V13 takes a key and a message whose bytes that must be zero are the same after `P` and after `m`. The Foundry test sets those bytes in every subset of the three fields, never the same in two. Made in `evm/gen.py` and generated again, it passes `scripts/check.py` and the 36 tests, at a bound of 82,949.
- V16 changes no answer: the bytes are refused at the end. It shows in the hash inputs alone: with a byte set after `P` it stops at a digit sum of its own, after 179 hashes, where the generated verifier runs the 812 of the specification and then refuses. It is held to that only as the generated verifier; in another bytecode it passes, as the Geas verifier does.
- V18 takes a code whose digits sum to 84, which is 340 less 256. The sum of 36 digits is 270 on average, and 84 is nearly seven standard deviations below: no search of `2^32` counters is likely to find one, so no signature shows it.
- V14 and V15 are clauses written to refuse, and V17 and V19 change the dispatcher that the compiler writes: none is a slip of `evm/gen.py`. They are the calls that nothing tested.

Two more, of one number each, that the sweep of the verifier in [sweeps.md](sweeps.md) made. They were put in the verifier at `27c690a` on 2026-12-15, built with `forge build`, and run as the generated verifier; `forge test` has 38 tests there.

| | Fault | `forge test` | `evm-property`, 100 cases |
| --- | --- | --- | --- |
| V20 | the first bit after `P` is not checked: `shl(161, P)` for `shl(160, P)` | 10 fail | each bit that must be zero, set alone, is refused |
| V21 | the first bit after `m` is not checked: `shl(65, m1)` for `shl(64, m1)` | 10 fail | each bit that must be zero, set alone, is refused |

- Every other property of `evm-property` passes each: the fourth property and `bytes that must be zero, set in more than one place` set the first byte after `P` to `0x80` alone about once in 3,000.
- The Foundry test flips each bit of the four words of a valid call, and fails ten tests on each: "a tampered call is accepted".
- The property fails each on its first case, shrunk to the first bit:

      ✗ each bit that must be zero, set alone, is refused failed after 1 test and 6 shrinks.
          with bit 0 after P set the verifier gives ok 0000000000000000000000000000000000000000000000000000000000000001

## The Geas verifier of pull request #26

This section is of 2026-12-11. Pull request #26 was closed on 2026-12-17 without a merge, and #120 put another Geas verifier in the place of the generated one.

`LEANSPHINCS_VERIFIER_RUNTIME=<runtime of evm/geas/LeanSphincs.bin> lake exe evm-property 300` ran the hand-written verifier of the open pull request #26 (head `2dc93d8`, 14,037 bytes of runtime code) in the place of the generated one.

- It answers as the specification on 300 cases, in every encoding, and on the 35 vectors.
- Its hash inputs are those of the specification, and no other, on every call where no byte that must be zero is set.
- A call refused at the counter of its top layer runs no more than 900 hashes there, on 300 cases.
- It has two paths: the offset `0xa0` is read in place, and any other offset is decoded by a `staticcall` to itself. Both gave the same answers.
- It is not held to `evm/gas.json`, which measures the generated verifier.
- Its own test, `evm/test/LeanSphincsGeas.t.sol`, calls it at the offset `0xc0` and compares it with the generated verifier.
- It takes a counter of `2^16` or more and an offset of 256 or more, reverts at a selector one bit away and at a call with value, and stops at a digit sum that is not the target, a sum of 84 included.
- It refuses bytes that must be zero wherever they are set, and it hashes them: its `tail` is `shl(64, P)`, and the check comes at the end. Only the refusal is asked of another bytecode.

No finding. It was run again on 2026-12-11 with the driver as it is now, the six properties above included.

## Checked once, by hand

The 469,912 gas of the calldata floor in the repository's `README.md` at `395169f` is `12,000 + 3,000 + 64 * 7,108`; at `27c690a` it was 390,040, the same sum at 5,860 bytes, with the figures of EIP-2780 and EIP-7976.

The gas of a call that reaches the root, fitted on the 31 vectors of the Foundry test that do: 80,972 for the frame, less 3 for each bit set among the 170 of the FORS indices and the 30 of the leaf, within 4 gas. By that fit no call uses more than 81,120 with the 145 of the caller, under the 81,200 of the Foundry test. No property holds it.

The bytecode of the open pull request #153 (head `0221469`, 10,295 bytes), which changes the chains of the verifier, ran in its place on 2026-12-23: the eleven properties of another bytecode pass at 100 cases.

## What was not found upstream

The issues and pull requests of `ethereum/lean-sphincs` up to #71 were read on 2026-12-11, and the titles of #87 to #167 on 2026-12-23.

- Of those, #132, open, asks the canonical `true` of the Foundry test; #153, open, changes the chains of the verifier; #154, open, verifies the Geas runtime and init code against `Scheme.Spec`. None adds a test of the padding set in more than one place, a digit sum far from the target, the low bit of the selector, a high bit of a head word or the same bits in two of them: finding 3. The proof of #154 covers the decoding of a call.
- #67 is finding 1, found there by other means on the same day, and merged.
- #55 and #56 are holes in the test vectors of the same kind as finding 2: the top leaf, and the digit sum. Both are closed.
- #58 adds a vector at a counter that is not the least. The property here signs layers again at other counters.
- #59 and #62 are the history of finding 1.
- #57 pins the compiler; #63 is about the length of a message.
- #69 and #70, closed and not merged, prove that the Yul of the verifier answers as `Spec.verify`.
- #26, open, tests its Geas verifier at another offset word. Nothing is about the offset word in the tests of `main`, and nothing anywhere is about the padding or bytes after it.
