"""The EVM verifier, run by the Python execution specs (EELS), and the signatures it is called with."""

#     selector                         The selector of `verify`.
#     call <calldata>                  Run the verifier: `<status> <output> <gas> <hash inputs>`.
#                                      The status is ok, revert or halt; the inputs of KECCAK256 are joined by `,`.
#     callvalue <calldata> <wei>       The same for a call that is not static and carries that value.
#     codecall <calldata> <word>       `<status> <output> <gas> <hashes>` of a call whose encoding hash of the
#                                      bottom layer gives that word.
#     stages <calldata>                `<status> <output> <gas> <kept>
#                                      <dispatch> <trees> <chains> <hash
#                                      inputs>`: whether the frame left the
#                                      state and the substate as they were,
#                                      the gas it had used when it took the
#                                      call data, the gas of the 17 FORS
#                                      trees, and of the chains of each
#                                      one-time key, joined by `,`.
#     callgas <calldata> <gas>         `<status> <output> <gas> <kept>` of a
#                                      frame with that much gas.  A halt is
#                                      named: `halt:OutOfGasError`.
#     forks                            The forks of the execution specs, the
#                                      oldest first.
#     forkcall <fork> <calldata>       `<status> <output> <gas> <pc> <byte>`
#                                      on that fork: where a halt was, and
#                                      the byte of the code there.
#     sign <key> <m>                   `<pk> <sig>`: a signature that the Python verifier accepts.
#     rootbit <key> <m> <bit>          `<pk> <sig>`: signed as the key whose root differs in one bit, by that key.
#     resign <key> <m> <sig> <layer> <total> <skip> <counter only>
#                                      The signature with one layer signed again at another counter.
#     resignfrom <key> <m> <sig> <layer> <start>
#                                      The same at the first counter from `start` on whose digits sum to the target.
#     verify <pk> <m> <sig>            `<true|false> <hash inputs>` of `sphincs.verify`.
#     vector <i>, rejected <i>         A vector of the Foundry test,
#                                      evm/test/LeanSphincs.t.sol:
#                                      `<label> <pk> <m> <sig>`.
#     counts                           How many vectors of each kind there are.
#     figures                          `<name>=<number>` each: `calldata`, the
#                                      bytes of a call in scripts/scheme.py;
#                                      `bound`, the gas under which the Foundry
#                                      test holds each vector it accepts;
#                                      `least` and `most`, the gas that
#                                      README.md records as measured.
#
# Bytes are in hexadecimal, `-` for none.  A key is named as `signer.py` says.
#
# The bytecode is evm/bytecode/leansphincs.hex, which `make build` assembles
# from evm/asm/main.eas.
# The fork is Prague, the `evm_version` of evm/foundry.toml.
#
# `LEANSPHINCS_VERIFIER_RUNTIME` names a file of another runtime bytecode with the same interface, to run in its
# place: what the repository records of the gas of its verifier is not its gas.

import dataclasses
import os
import re
import sys

# The interpreter runs isolated, so the directory of this file is not on the path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import common  # noqa: E402
import foundry  # noqa: E402
import machine  # noqa: E402
import signer  # noqa: E402
from common import sphincs, tohex, unhex  # noqa: E402

FORK = "prague"
CALLER = machine.CALLER
TARGET = bytes.fromhex("c0de" * 10)
GAS = machine.GAS
N = sphincs.N

RUNTIME = os.path.join(common.ROOT, "evm", "bytecode", "leansphincs.hex")
OTHER = os.environ.get("LEANSPHINCS_VERIFIER_RUNTIME")
if OTHER:
    CODE = open(OTHER, "rb").read()
else:
    CODE = bytes.fromhex(open(RUNTIME).read())
SELECTOR = common.keccak256(b"verify(bytes,bytes,bytes)")[:4]


def instructions(code):
    """The program counters at which an instruction of `code` starts."""
    pc, found = 0, []
    while pc < len(code):
        found.append(pc)
        pc += 1 + (code[pc] - 0x5F if 0x60 <= code[pc] <= 0x7F else 0)
    return found


def marks_of(code):
    """Where the stages of the verifier start and end in its code, by the
    instructions there, or nothing for a code that has not each once.

    `verify`: the jump destination that the dispatcher reaches on call data
    that it takes.  `fors`: the first instruction of the first FORS tree.
    `roots`: the first after the last tree.  `chains`: the first instruction
    of the 40 chains of a one-time key, after the copy of their starts.
    `key`: the first after the last chain."""
    patterns = {
        "verify": "5b610144355f52",
        "fors": "8160f61c6103ff16",
        "roots": "505061017e606020",
        "copy": "37",
        "key": "505061034a606020",
    }
    starts = instructions(code)
    found = {}
    for name, pattern in patterns.items():
        pattern = bytes.fromhex(pattern)
        at = [pc for pc in starts if code[pc : pc + len(pattern)] == pattern]
        if len(at) != 1:
            return None
        found[name] = at[0]
    found["chains"] = found.pop("copy") + 1
    return found


MARKS = marks_of(CODE)


@dataclasses.dataclass
class Run:
    """A frame of the verifier, run to its end."""

    status: str
    output: bytes
    gas: int
    inputs: list
    # Whether the state and the substate are as before the frame.
    kept: bool
    watch: machine.Watch


def frame(data, value=0, code=None, gas=GAS, fork=FORK, marks=()):
    """A call of the verifier with `data`, with `gas` for its frame.

    The call is static.  With `value` it is not, and carries that many wei.  With `code`, the encoding hash of the
    bottom layer gives that word in the place of its own: the hash after the digest, the FORS trees and their
    roots."""
    m = machine.machine(fork)
    accounts = {TARGET: (1, 0, CODE)}
    if value:
        accounts[CALLER] = (0, value, b"")
    state = machine.new_state(m, accounts)
    root = m.state.state_root(state)
    message = machine.message(
        m, state, TARGET, CODE, data, gas, value, static=value == 0
    )
    warm = machine.warmed(message)
    inputs = []

    def on_hash(preimage):
        inputs.append(preimage)
        if code is not None and len(inputs) == sphincs.K * (sphincs.A + 1) + 3:
            return code
        return None

    watch = machine.Watch(marks)
    evm = machine.watched(
        lambda: m.interpreter.process_message(message), watch, on_hash, m
    )
    kept = (
        m.state.state_root(state) == root
        and machine.substate_of(evm) == (0, 0, 0)
        and machine.warmed(evm) == warm
    )
    status = machine.status_of(evm.error)
    used = gas - int(evm.gas_left)
    return Run(status, bytes(evm.output), used, inputs, kept, watch)


def call(data, value=0, code=None):
    """`frame` with all the gas of a block: status, output, gas used by the
    frame, hash inputs.  The status is ok, revert or halt."""
    run = frame(data, value, code)
    return run.status.split(":")[0], run.output, run.gas, run.inputs


def stages(data):
    """`frame`, and the gas of its stages: what the frame had used at
    `verify`, what the 17 FORS trees used, and what the chains of each
    one-time key used.  A stage that the frame did not reach and leave is
    missing."""
    if MARKS is None:
        raise ValueError("the stages of this bytecode are not known")
    run = frame(data, marks=MARKS.values())
    at = run.watch.at
    dispatch = at.get(MARKS["verify"], [None])[0]
    fors = None
    if MARKS["roots"] in at:
        fors = at[MARKS["roots"]][0] - at[MARKS["fors"]][0]
    starts, ends = at.get(MARKS["chains"], []), at.get(MARKS["key"], [])
    chains = [end - start for start, end in zip(starts, ends)]
    return run, dispatch, fors, chains


def join(inputs):
    return ",".join(data.hex() for data in inputs) or "-"


# The vectors of the Foundry test.


ACCEPTED, REFUSED = foundry.read_vectors()


def show_vector(vector):
    label, pk, m, sig = vector
    return "\t".join([label, tohex(pk), tohex(m), tohex(sig)])


# What the repository records of a call.


def figures():
    """The bytes of a call, and the gas of one that is accepted.

    The Foundry test holds each vector it accepts under a bound, and
    README.md gives the least and the most gas that it measured."""
    path = os.path.join(common.ROOT, "evm", "test", "LeanSphincs.t.sol")
    readme = open(os.path.join(common.ROOT, "README.md")).read()
    (bound,) = re.findall(r"require\(used <= ([\d_]+),", open(path).read())
    # The two figures are joined by an en dash.
    ((least, most),) = re.findall(
        r"warm call, ([\d,]+)\u2013([\d,]+) measured", readme
    )
    found = {
        "calldata": common.scheme.CALLDATA,
        "bound": int(bound.replace("_", "")),
        "least": int(least.replace(",", "")),
        "most": int(most.replace(",", "")),
    }
    return "\t".join(f"{name}={value}" for name, value in found.items())


def answer(words):
    match words:
        case ["selector"]:
            return tohex(SELECTOR)
        case ["call", data]:
            status, output, gas, inputs = call(unhex(data))
            return "\t".join([status, tohex(output), str(gas), join(inputs)])
        case ["callvalue", data, value]:
            status, output, gas, inputs = call(unhex(data), value=int(value))
            return "\t".join([status, tohex(output), str(gas), join(inputs)])
        case ["codecall", data, word]:
            status, output, gas, inputs = call(unhex(data), code=unhex(word))
            return "\t".join([status, tohex(output), str(gas), str(len(inputs))])
        case ["stages", data]:
            run, dispatch, fors, chains = stages(unhex(data))
            return "\t".join([
                run.status,
                tohex(run.output),
                str(run.gas),
                "1" if run.kept else "0",
                "-" if dispatch is None else str(dispatch),
                "-" if fors is None else str(fors),
                ",".join(map(str, chains)) or "-",
                join(run.inputs),
            ])
        case ["callgas", data, gas]:
            run = frame(unhex(data), gas=int(gas))
            return "\t".join([
                run.status,
                tohex(run.output),
                str(run.gas),
                "1" if run.kept else "0",
            ])
        case ["forks"]:
            return "\t".join(machine.forks())
        case ["forkcall", fork, data]:
            run = frame(unhex(data), fork=fork)
            at = run.watch.fault
            return "\t".join([
                run.status,
                tohex(run.output),
                str(run.gas),
                "-" if at is None else str(at),
                "-" if at is None or at >= len(CODE) else str(CODE[at]),
            ])
        case ["figures"]:
            return figures()
        case ["sign", name, m]:
            pk, _ = signer.key(name)
            sig = signer.sign(name, unhex(m))
            assert sphincs.verify(pk, unhex(m), sig)
            return tohex(pk) + "\t" + tohex(sig)
        case ["rootbit", name, m, bit]:
            pk, _ = signer.key(name)
            root = (int.from_bytes(pk[N:], "big") ^ (1 << int(bit))).to_bytes(N, "big")
            return tohex(pk[:N] + root) + "\t" + tohex(signer.sign(name, unhex(m), root))
        case ["resign", name, m, sig, layer, total, skip, counter_only]:
            return tohex(
                signer.resign(name, unhex(m), unhex(sig), int(layer), int(total), int(skip), counter_only == "1")
            )
        case ["resignfrom", name, m, sig, layer, start]:
            return tohex(signer.resign(name, unhex(m), unhex(sig), int(layer), sphincs.T, 0, False, int(start)))
        case ["verify", pk, m, sig]:
            ok, inputs = common.logged(lambda: sphincs.verify(unhex(pk), unhex(m), unhex(sig)))
            return ("true" if ok else "false") + "\t" + join(inputs)
        case ["vector", i]:
            return show_vector(ACCEPTED[int(i)])
        case ["rejected", i]:
            return show_vector(REFUSED[int(i)])
        case ["counts"]:
            return f"{len(ACCEPTED)}\t{len(REFUSED)}"
    return "error unknown command"


if __name__ == "__main__":
    common.serve(answer)
