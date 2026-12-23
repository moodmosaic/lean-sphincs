"""The EVM verifier, run by the Python execution specs (EELS), and the signatures it is called with."""

#     selector                         The selector of `verify`.
#     call <calldata>                  Run the verifier: `<status> <output> <gas> <hash inputs>`.
#                                      The status is ok, revert or halt; the inputs of KECCAK256 are joined by `,`.
#     callvalue <calldata> <wei>       The same for a call that is not static and carries that value.
#     codecall <calldata> <word>       `<status> <output> <gas> <hashes>` of a call whose encoding hash of the
#                                      bottom layer gives that word.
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
import importlib
import os
import re
import sys

# The interpreter runs isolated, so the directory of this file is not on the path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import common  # noqa: E402
import signer  # noqa: E402
from common import sphincs, tohex, unhex  # noqa: E402
from ethereum_types.bytes import Bytes20, Bytes32  # noqa: E402
from ethereum_types.numeric import U64, U256, Uint  # noqa: E402

FORK = "ethereum.forks.prague"
vm = importlib.import_module(FORK + ".vm")
interpreter = importlib.import_module(FORK + ".vm.interpreter")
state_module = importlib.import_module(FORK + ".state")
fork_types = importlib.import_module(FORK + ".fork_types")
exceptions = importlib.import_module(FORK + ".vm.exceptions")
keccak_instruction = importlib.import_module(FORK + ".vm.instructions.keccak")

CALLER = bytes.fromhex("ca" * 20)
TARGET = bytes.fromhex("c0de" * 10)
GAS = 30_000_000
N = sphincs.N

RUNTIME = os.path.join(common.ROOT, "evm", "bytecode", "leansphincs.hex")
OTHER = os.environ.get("LEANSPHINCS_VERIFIER_RUNTIME")
if OTHER:
    CODE = open(OTHER, "rb").read()
else:
    CODE = bytes.fromhex(open(RUNTIME).read())
SELECTOR = common.keccak256(b"verify(bytes,bytes,bytes)")[:4]


def build(cls, values):
    """An instance of a dataclass from the values it has fields for."""
    return cls(**{field.name: values[field.name] for field in dataclasses.fields(cls)})


def call(data, value=0, code=None):
    """A call of the verifier with `data`: status, output, gas used by its frame, hash inputs.

    The call is static.  With `value` it is not, and carries that many wei.  With `code`, the encoding hash of the
    bottom layer gives that word in the place of its own: the hash after the digest, the FORS trees and their
    roots."""
    state = state_module.State()
    if value:
        state_module.set_account(state, Bytes20(CALLER), fork_types.Account(Uint(0), U256(value), b""))
    state_module.set_account(state, Bytes20(TARGET), fork_types.Account(Uint(1), U256(0), CODE))
    block_env = build(
        vm.BlockEnvironment,
        {
            "chain_id": U64(1),
            "state": state,
            "block_gas_limit": Uint(GAS),
            "block_hashes": [],
            "coinbase": Bytes20(bytes(20)),
            "number": Uint(1000),
            "time": U256(1_700_000_000),
            "base_fee_per_gas": Uint(7),
            "prev_randao": Bytes32(b"\x11" * 32),
            "excess_blob_gas": U64(0),
            "parent_beacon_block_root": Bytes32(b"\x22" * 32),
        },
    )
    tx_env = build(
        vm.TransactionEnvironment,
        {
            "origin": Bytes20(CALLER),
            "gas_price": Uint(10),
            "gas": Uint(GAS),
            "access_list_addresses": set(),
            "access_list_storage_keys": set(),
            "transient_storage": state_module.TransientStorage(),
            "blob_versioned_hashes": (),
            "authorizations": (),
            "index_in_block": Uint(0),
            "tx_hash": None,
            "traces": [],
        },
    )
    message = build(
        vm.Message,
        {
            "block_env": block_env,
            "tx_env": tx_env,
            "caller": Bytes20(CALLER),
            "target": Bytes20(TARGET),
            "current_target": Bytes20(TARGET),
            "gas": Uint(GAS),
            "value": U256(value),
            "data": data,
            "code_address": Bytes20(TARGET),
            "code": CODE,
            "depth": Uint(0),
            "should_transfer_value": value > 0,
            "is_static": value == 0,
            "accessed_addresses": {Bytes20(CALLER), Bytes20(TARGET)},
            "accessed_storage_keys": set(),
            "disable_precompiles": False,
            "parent_evm": None,
        },
    )
    inputs = []
    real = keccak_instruction.keccak256

    def logging(preimage):
        inputs.append(bytes(preimage))
        if code is not None and len(inputs) == sphincs.K * (sphincs.A + 1) + 3:
            return code
        return real(preimage)

    keccak_instruction.keccak256 = logging
    try:
        evm = interpreter.process_message(message)
    finally:
        keccak_instruction.keccak256 = real
    if evm.error is None:
        status = "ok"
    elif isinstance(evm.error, exceptions.Revert):
        status = "revert"
    else:
        status = "halt"
    return status, bytes(evm.output), GAS - int(evm.gas_left), inputs


def join(inputs):
    return ",".join(data.hex() for data in inputs) or "-"


# The vectors of the Foundry test.


def read_vectors():
    path = os.path.join(common.ROOT, "evm", "test", "LeanSphincs.t.sol")
    text = open(path).read()
    part = r'hex"(\w+)"'
    triple = rf"{part}, {part},\s*{part}"
    # The first vector is a function of the test, which `scripts/check.py`
    # reads too.
    first = re.findall(
        rf"pk = {part};\s*message = {part};\s*sig = {part};", text
    )
    assert len(first) == 1
    accepted = [("python_key0_0", *first[0])]
    accepted += re.findall(rf'check\("(\w+)", {triple}\)', text)
    refused = re.findall(
        rf"refused\(abi\.encodeCall\(v\.verify, \({triple}\)\), "
        rf'"(\w+): accepted"\)',
        text,
    )

    def parts(words):
        return tuple(bytes.fromhex(word) for word in words)

    accepted = [(label, *parts(rest)) for label, *rest in accepted]
    refused = [(label, *parts(rest)) for *rest, label in refused]
    return accepted, refused


ACCEPTED, REFUSED = read_vectors()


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
