# The statements of the bytecode's proof, in the execution specs

Driver `Property/Contract.lean`, oracle `oracle/contract.py` over `oracle/machine.py`; and three properties of `evm-property`, in `Property/Evm/Gas.lean`.

    (cd evm && forge build)
    cd tests/property
    lake exe contract-property 300
    lake exe evm-property 300

Pull request #154 proves what `evm/bytecode/leansphincs.hex` and `evm/bytecode/leansphincs_initcode.hex` do, on EthLib's model of the EVM; its `evm/formal/README.md` has the statements, read at `50d6b5f`.
The two bytecodes it proves about are those of `f563f22`: 10,362 and 10,380 bytes, Keccak-256 `7f4f0106...0375ba` and `9fcb03c9...4a058c`, compared byte for byte with the two numbers of its `LeanSphincsFv/Code.lean`.
Here the same bytes run in the Python execution specs (`ethereum-execution` 2.20.0), and each number of a statement that the specs can give is held to what they give.
Nothing here reads the pull request: its numbers are written in the properties.

The execution specs contradict no statement.

## What was tested

| Property | Statement | Against | Cases | Result |
| --- | --- | --- | --- | --- |
| the gas of a frame is the most of its stage, less what its digest and digits save | `answers` and "Gas and EIP-150": 80,968 for a frame, 184 and 80,784 of it for the call data and the rest, 22,659 for the FORS trees, 17,374 for the chains of a layer | the gas of the frame, and of its stages by program counter; a model computed from the hashes of `Spec.verify`; the state and the substate | 100 | pass |
| a call answers on the gas that it uses, and runs out on any less | `answers`: an answer on 80,968 gas or more | frames with the gas of the call, with more, with one less and with any less | 25 | pass |
| the gas of the vectors of the Foundry test, of the frame alone | 80,638 to 80,716 for the accepted, 23,237 for `python_sum_below_layer0`, 188 for malformed padding | the 37 vectors, and the 10 accepted with a byte of padding set | 1 | pass |
| a frame of the initcode returns the verifier for 2,180 gas, and reverts for 20 with value | `initcode_returns_code`, `initcode_reverts_of_value` | a frame on any gas, static or not, with bytes after the initcode and with call data; the state and the substate | 100 | pass |
| a creation leaves the verifier when its frame has 2,074,580 gas, and nothing on less | the same two, with the deposit of the code | a signed transaction, CREATE, CREATE2 at any salt, CREATE in a static frame; `RUNTIME_CODEHASH`; a call of the code that was created | 100 | pass |
| the library takes the account whose code is the verifier, and no other | `RUNTIME_CODEHASH` of `evm/src/LeanSphincs.sol` | EXTCODEHASH; `requireValidExternal` of `evm/test/LeanSphincs.t.sol`, as Foundry compiled it | 100 | pass |
| a caller forwards the gas of EIP-150: 82,353 held is the least that forwards 80,968 | "Gas and EIP-150": 82,353 held before a STATICCALL forward 80,968, and 81,068 forward 79,703 | a contract that holds a drawn gas before a STATICCALL of the warm verifier, with a drawn gas operand | 100 | pass |
| every fork from Shanghai on answers as Prague, and none before runs PUSH0 | "every modeled fork from Shanghai onward" | the 20 forks of the specs, Frontier to BPO2 | 25 | pass |

The rows are of a run of each driver at 100 cases on 2026-12-23 at `5b2293d`: `contract-property` 40 s, `evm-property` 11 min 21 s.

## The gas of a frame

The oracle reads the gas that the frame had used at five program counters, which it finds by the instructions there: the jump destination after the dispatcher, the first and the last instruction of the FORS trees, and those of the 40 chains of a one-time key.

- A call that reverts uses 188, whatever its bytes, and 184 are used when the frame has taken its call data.
- The FORS trees use 22,659 less 3 for each bit set in the 17 indices: a node is hashed with its sibling in the order of that bit, and one order takes a `SWAP1` less.
- The chains of a one-time key use 17,374 less 1 for each digit 0: the first step of a chain pushes its position with `PUSH0`. Those of the bottom layer use 4 more, as below.
- A frame that reaches the root uses 80,968, less 3 for each bit set in the 170 of the FORS indices and the 30 of the leaf, and less 1 for each digit 0 of the three one-time signatures. One that refuses at the digit sum of layer 0, 1 or 2 uses 23,483, 42,215 or 60,788, less what the stages before it saved; the statement gives no number for these, and they are measured.

The model gives the gas of every call that was drawn, to the unit, from the digest and the three encoding hashes that `Spec.verify` computes.
Its most is the 80,968 of the statement, exactly: a digest with none of the 200 bits set and three one-time signatures with no digit 0.
A digest has a hundred of the bits set on average, so no signer finds one; the accepted vector that uses the most, `python_top_leaf_80000`, uses 80,716, which is 252 under the bound, and two of the hundred calls of the run above came within 250 of it.

The README of the pull request says that the passing chains "cost at most 17,374 gas per layer".
Between the first and the last instruction of the chains, the bottom layer uses up to 17,378: the `MLOAD` of its last chain is the first instruction to touch the word of memory at `0x6e0`, and the 4 of that growth are charged there.
The proof counts those 4 apart from its `chainsGas`, in `wotsGasFirst`, and the bound of the frame has them; the sentence holds of the chains as the proof counts them, and is 4 short of what a tracer sees for the bottom layer.

The verifier reads no gas: a frame answers on exactly the gas that it uses, the same on any more, and on any less it halts out of gas, with no output and the state as it was.

## The constructor and a creation

A frame of the initcode with no value returns the 10,362 bytes of the verifier for 2,180 gas, and one with value reverts with no output for 20; on 2,179 and on 19 it halts out of gas.
Bytes after the initcode, call data and a static frame change neither the bytes nor the gas.

A creation charges 200 gas more for each byte that it leaves: 2,072,400 for the verifier, so its frame needs 2,074,580.
With that it leaves the verifier at its address and uses exactly that; with 2,074,579 the initcode returns, the deposit cannot be paid, and the frame loses all its gas and leaves no code.
The code that a creation leaves has the Keccak-256 `RUNTIME_CODEHASH`, and answers each vector of the Foundry test, a call with a byte of padding set and any bytes as the verifier of `evm-property` does, in the same gas.

- By CREATE and CREATE2 the frame of the creation is given any gas, to the unit: the contract that creates stops after the instruction, so it needs none of the 64th that it keeps.
- A transaction pays at least the floor of EIP-7623 for its call data: 198,704 gas over its intrinsic gas for the initcode alone. One whose frame would have less is not taken, and one with value, whose frame reverts for 20, pays the floor.
- A contract that was called statically halts at CREATE.

## The library

`LeanSphincs.requireValidVerifier` is run in the test contract of `evm/test/LeanSphincs.t.sol`, by its `requireValidExternal`: `forge build` (forge 1.9.0, solc 0.8.39) writes `evm/out/LeanSphincs.t.sol/LeanSphincsTest.json`, and the oracle puts its deployed bytecode in the state.
The oracle refuses a build whose metadata has other hashes than the two sources of the tree.

It takes the account whose code is the verifier, and returns its address.
It refuses every other with `InvalidVerifierCodehash`, the address, `RUNTIME_CODEHASH` and the hash that EXTCODEHASH gives: zero for no account, the Keccak-256 of nothing for an account with a balance and no code, and that of the code for the verifier with a byte changed, added or cut, for the initcode and for any other code.

An account that delegates to the verifier under EIP-7702 has the 23 bytes `ef0100` and the address as its code: the library refuses it, by the hash of those bytes, and a call of it runs the verifier and answers as it does, in the same gas.
So an address can verify and not be one that the library takes.
No document of the repository speaks of delegation, so this is a note.

## Forwarding

A frame gets all but a 64th of what its caller has left after the call is paid for, or the gas operand when that is less.
A contract in the specs holds a drawn gas before a STATICCALL of the verifier, which is warm, so the call costs 100, and its memory is as large as it gets before the call.

- With 82,353 held the frame gets 80,968, with 82,352 it gets 80,967, and with 81,068 it gets 79,703: the three numbers of the statement.
- The frame answers when it gets the gas of its call or more, and with one less it runs out and the caller sees a call that failed. `python_key0_0` uses 80,668: a caller that holds 81,068 gets no answer for it.
- A cold verifier costs 2,600, and 82,353 held then forward 78,507 (fault F1).

## Forks

The specs hold 20 forks, from Frontier to BPO2.
On Shanghai, Cancun, Prague, Osaka, BPO1 and BPO2 a call has the same status, output and gas, and the initcode returns the verifier for 2,180 gas, or reverts for 20 with value.
On each of the 14 before, the verifier halts at its second instruction, the `PUSH0` at program counter 1, and the initcode at the `PUSH0` at 10, or at the one at 15 with value: an invalid instruction, which takes all the gas of the frame.

## Finding

### 14. The Foundry test passes a library that checks the size of the code

With the check of `requireValidVerifier` replaced by `verifier.code.length != 10362` (fault X1), `forge test` passes its 41 tests.
`test_library_helpers` gives the library the verifier, the test contract and the zero address, and no code of the verifier's size.
The property here gives it the verifier with one byte changed, at any position, and fails X1 on the first such account.

## Seeded faults

Each is one change in a copy of the tree, with the bytecodes assembled again by geas v0.3.3; the copy differs from a clean export of `395169f` in that change alone.

| Fault | Change | Property that fails | On |
| --- | --- | --- | --- |
| G20 | a `JUMPDEST` more in the dispatcher | the gas of a frame; the gas of the vectors | 185 for 184 |
| G21 | a `JUMPDEST` more where a node is hashed with its bit 0 | the gas of a frame; the gas of the vectors | 22,477 for the 22,395 of the FORS trees |
| G22 | the verifier reverts when it has less than 100,000 gas | a call answers on the gas that it uses | a revert on 80,705 gas, and `true` on a block's |
| I1 | the constructor does not read the value | a frame of the initcode; a creation | 1 wei and 2,177 gas: out of gas, where the revert uses 20 |
| I2 | the constructor copies one byte less than it returns | a frame of the initcode; a creation | the last byte of the code |
| I3 | a `JUMPDEST` more in the constructor | a frame of the initcode; a creation | out of gas on 2,180 |
| X1 | the library takes any code of 10,362 bytes | the library takes the account whose code is the verifier | the verifier with the low bit of its first byte flipped |
| X2 | the last digit of `RUNTIME_CODEHASH` is another | the same | the verifier |
| F1 | the oracle leaves the verifier cold before the call | a caller forwards the gas of EIP-150 | 78,507 forwarded for 80,968 |
| G23 | the verifier runs `TLOAD`, assembled for Cancun | every fork from Shanghai on | Shanghai, which halts at the `TLOAD` at 96 |
| G24 | the verifier is assembled for Paris | the same | Frontier, which halts at the `SHR` at 6 |

`forge test` was run for the two of the library: X1 passes its 41 tests, and X2 fails in the constructor of the test contract.
F1 is a fault of the oracle and not of the tree: the property holds the specs to a formula, and the fault shows that it reads the cost of the call.

## Not held

- `decode_eq_some`. `decode` of `Property/Evm/Call.lean` is the same condition, the call data being `abi.encodeCall` of a key and a message of 40 bytes and a signature of 6,772, and `evm-property` holds the verifier to it; the fields of the statement were not written out a second time, and the 480 bits of padding are not each set alone in every run.
- Call data of `2^64` bytes or more, which the statement leaves out.
- `processMessage_answers`, the statement of a whole message call: a frame and a signed creation are run, and no call by a transaction.
- `meets_answers_meter`, of the state gas meter from Glamsterdam on: the specs at 2.20.0 hold no fork after BPO2.
