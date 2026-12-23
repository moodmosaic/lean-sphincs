"""The verifier as a contract, run by the Python execution specs (EELS): its
constructor, the check of its code hash, a call that forwards gas to it, and
the forks it runs on."""

#     runtime, initcode          The bytecodes of evm/bytecode/.
#     codehash                   `RUNTIME_CODEHASH` of evm/src/LeanSphincs.sol.
#     addresses                  `<verifier> <target>`: where `hash` and
#                                `forward` keep the verifier, and the account
#                                that they are asked about.
#     init <fork> <value> <gas> <static> <appended> <calldata>
#                                A frame of the initcode, with bytes after it:
#                                `<status> <output> <gas> <kept> <pc> <byte>`.
#                                `kept`: the state and the substate are as
#                                before.  `pc`, `byte`: where a halt was, and
#                                the byte of the code there.
#     create <how> <salt> <value> <gas> <appended> <calldata>
#                                A creation from the initcode, whose frame
#                                has `gas`: by a transaction (`tx`), by
#                                CREATE or CREATE2 of a contract (`create`,
#                                `create2`), or by CREATE of a contract that
#                                was called statically (`static`).
#                                `<status> <result> <address> <given> <used>
#                                <floor> <code> <call>`: the status of the
#                                creator, the word that the instruction
#                                left on the stack, the address that the
#                                creation is for,
#                                the gas that its frame got and the gas that
#                                the creation took from its creator, the gas
#                                over the intrinsic one that a transaction
#                                pays at least, the code at the address
#                                after, and `<status>,<output>,<gas>` of a
#                                call of that code with `calldata`.
#     hash <code>                An account with that code, `none` for no
#                                account and `-` for one with a balance and
#                                no code: `<word> <status> <output>`, what
#                                EXTCODEHASH gives for it, and the answer of
#                                `requireValidExternal`, compiled by Foundry
#                                from evm/test/LeanSphincs.t.sol.
#     forward <held> <operand> <code> <calldata>
#                                A contract that holds `held` gas before a
#                                STATICCALL of the verifier with the gas
#                                operand `operand`, the verifier warm:
#                                `<status> <success> <size> <word> <held>
#                                <given> <used> <frame>`, the status of the
#                                caller, the flag and the size of what came
#                                back, its first word, the gas held, the gas
#                                that the frame of the verifier got and
#                                used, and its status.  With a `code` other
#                                than `-`, the call is to an account with
#                                that code.
#
# Any other command is one of `oracle/evm.py`.
#
# The fork is Prague, but for `init`.

import json
import os
import re
import sys

# The interpreter runs isolated, so the directory of this file is not on the
# path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import common  # noqa: E402
import evm  # noqa: E402
import machine  # noqa: E402
from common import tohex, unhex  # noqa: E402
from ethereum_types.bytes import Bytes20  # noqa: E402

FORK = evm.FORK
CALLER = machine.CALLER
GAS = machine.GAS
BYTECODE = os.path.join(common.ROOT, "evm", "bytecode")
RUNTIME = bytes.fromhex(
    open(os.path.join(BYTECODE, "leansphincs.hex")).read()
)
INITCODE = bytes.fromhex(
    open(os.path.join(BYTECODE, "leansphincs_initcode.hex")).read()
)
WRAPPER_SOURCE = os.path.join(common.ROOT, "evm", "src", "LeanSphincs.sol")
ARTIFACT = os.path.join(
    common.ROOT, "evm", "out", "LeanSphincs.t.sol", "LeanSphincsTest.json"
)

VERIFIER = evm.TARGET
TARGET = bytes.fromhex("7a" * 20)
FACTORY = bytes.fromhex("fac7" * 10)
FORWARDER = bytes.fromhex("f0" * 20)
PROBE = bytes.fromhex("9b" * 20)
WRAPPER = bytes.fromhex("3a" * 20)
RICH = 10**24


def codehash():
    (word,) = re.findall(
        r"RUNTIME_CODEHASH = 0x([0-9a-f]{64});", open(WRAPPER_SOURCE).read()
    )
    return bytes.fromhex(word)


def show(number):
    return "-" if number is None else str(number)


def run_frame(m, state, target, code, data, gas, value=0, static=False,
              warm=()):
    """A frame of `code` at `target`: the frame and what a tracer saw."""
    message = machine.message(
        m, state, target, code, data, gas, value, static, warm
    )
    watch = machine.Watch()
    frame = machine.watched(
        lambda: m.interpreter.process_message(message), watch
    )
    return frame, watch


def used_by(frame, gas):
    return gas - int(frame.gas_left)


# The constructor.


def init(fork, value, gas, static, appended, data):
    m = machine.machine(fork)
    code = INITCODE + appended
    state = machine.new_state(m, {CALLER: (0, value, b"")} if value else {})
    root = m.state.state_root(state)
    message = machine.message(
        m, state, TARGET, code, data, gas, value, static
    )
    warm = machine.warmed(message)
    watch = machine.Watch()
    frame = machine.watched(
        lambda: m.interpreter.process_message(message), watch
    )
    kept = (
        m.state.state_root(state) == root
        and machine.substate_of(frame) == (0, 0, 0)
        and machine.warmed(frame) == warm
    )
    at = watch.fault
    return "\t".join([
        machine.status_of(frame.error),
        tohex(bytes(frame.output)),
        str(used_by(frame, gas)),
        "1" if kept else "0",
        show(at),
        "-" if at is None or at >= len(code) else str(code[at]),
    ])


def words(size):
    return (size + 31) // 32


def factory(salt):
    """A contract that creates from its call data, with the value it was
    sent, and stops: the word that the instruction leaves is on its stack.
    It needs no gas after the creation, so the frame of the creation can be
    given any gas."""
    copy = "365f5f37"
    if salt is None:
        make = "365f34f0"
    else:
        make = "7f" + salt.hex() + "365f34f5"
    return bytes.fromhex(copy + make)


def least_before(given):
    """The least gas that, less its 64th part, is `given`."""
    held = given + given // 63
    while held - held // 64 < given:
        held += 1
    while held and (held - 1) - (held - 1) // 64 >= given:
        held -= 1
    assert held - held // 64 == given
    return held


def call_code(m, state, address, data):
    """A call of the code at `address`, as `evm.call` of the verifier."""
    code = bytes(m.state.get_account(state, Bytes20(address)).code)
    frame, _ = run_frame(m, state, address, code, data, GAS, static=True)
    return ",".join([
        machine.status_of(frame.error).split(":")[0],
        tohex(bytes(frame.output)),
        str(used_by(frame, GAS)),
    ])


def create(how, salt, value, gas, appended, data):
    m = machine.machine(FORK)
    code = INITCODE + appended
    watch = machine.Watch()
    floor = 0
    if how == "tx":
        state = machine.new_state(m, {machine.SENDER: (0, RICH, b"")})
        address = machine.created_by(machine.SENDER, 0)
        plain = machine.transaction(m, None, code, GAS, value)
        intrinsic, least = m.transactions.calculate_intrinsic_cost(plain)
        floor = max(0, int(least) - int(intrinsic))
        used, error = machine.transact(
            m, state, None, code, int(intrinsic) + gas, value, watch=watch
        )
        if error:
            refused = [error, "-", tohex(address), "-", "-", str(floor)]
            return "\t".join(refused + ["-", "-"])
        status, result = "ok", b""
        used -= int(intrinsic)
        given = watch.frames[0]["gas"] if watch.frames else gas
    else:
        maker = factory(salt if how == "create2" else None)
        if how == "create2":
            address = machine.created2_by(FACTORY, salt, code)
        else:
            address = machine.created_by(FACTORY, 1)
        state = machine.new_state(m, {
            CALLER: (0, value, b""),
            FACTORY: (1, 0, maker),
        })
        # What the factory uses before it creates: its instructions, the
        # memory and the copy of the initcode.  What the creation costs
        # before its frame starts.
        size = words(len(code))
        before = 2 + 2 + 2 + 3 + 3 * size + 3 * size + size * size // 512
        before += (3 if how == "create2" else 0) + 2 + 2 + 2
        cost = 32000 + 2 * size + (6 * size if how == "create2" else 0)
        total = before + cost + least_before(gas)
        frame, watch = run_frame(
            m, state, FACTORY, maker, code, total, value,
            static=how == "static",
        )
        assert watch.held == [total - before], (watch.held, total - before)
        status = machine.status_of(frame.error)
        children = [f for f in watch.frames if f["depth"] == 1]
        given = children[0]["gas"] if children else None
        used, result = None, b""
        if status == "ok":
            used = used_by(frame, total) - before - cost
            result = watch.frames[0]["top"].to_bytes(32, "big")
    deployed = bytes(m.state.get_account(state, Bytes20(address)).code)
    then = call_code(m, state, address, data) if deployed else "-"
    return "\t".join([
        status,
        tohex(result),
        tohex(address),
        show(given),
        show(used),
        str(floor),
        tohex(deployed),
        then,
    ])


# The code hash.


def artifact():
    """The test contract that Foundry compiled, and the selector of the
    function that hands an address to the check of the library.  A build
    from other sources than those of the tree is refused."""
    if not os.path.exists(ARTIFACT):
        raise ValueError("no build of the wrapper: run `forge build` in evm/")
    built = json.load(open(ARTIFACT))
    sources = built["metadata"]["sources"]
    for name in ("src/LeanSphincs.sol", "test/LeanSphincs.t.sol"):
        path = os.path.join(common.ROOT, "evm", name)
        now = "0x" + common.keccak256(open(path, "rb").read()).hex()
        if sources[name]["keccak256"] != now:
            raise ValueError(
                f"the build of evm/{name} is old: run `forge build` in evm/"
            )
    code = bytes.fromhex(built["deployedBytecode"]["object"][2:])
    selector = built["methodIdentifiers"]["requireValidExternal(address)"]
    return code, bytes.fromhex(selector)


def accounts_with(code):
    """The verifier, and the account that is asked about."""
    accounts = {VERIFIER: (1, 0, RUNTIME)}
    if code is not None:
        accounts[TARGET] = (0, 1, b"") if code == b"" else (1, 0, code)
    return accounts


def code_of(text):
    return None if text == "none" else unhex(text)


def hash_of(code):
    m = machine.machine(FORK)
    wrapper, selector = artifact()
    state = machine.new_state(m, accounts_with(code))
    # PUSH20 TARGET, EXTCODEHASH, PUSH0, MSTORE, PUSH1 32, PUSH0, RETURN.
    probe = bytes.fromhex("73" + TARGET.hex() + "3f5f5260205ff3")
    frame, _ = run_frame(m, state, PROBE, probe, b"", GAS, static=True)
    assert frame.error is None
    word = bytes(frame.output)
    data = selector + bytes(12) + TARGET
    frame, _ = run_frame(m, state, WRAPPER, wrapper, data, GAS, static=True)
    return "\t".join([
        tohex(word),
        machine.status_of(frame.error),
        tohex(bytes(frame.output)),
    ])


# A call that forwards gas.


def forwarder(target, operand):
    """A contract that calls `target` statically with its own call data and
    that gas operand, and returns the first word that came back, the flag of
    the call and the size of what came back.  Its memory is as large as it
    gets before the call, so the call pays for none."""
    return bytes.fromhex(
        "5f611fe052"
        "365f5f37"
        "60205f365f73" + target.hex()
        + "7f" + operand.to_bytes(32, "big").hex() + "fa"
        "602052"
        "3d604052"
        "60605ff3"
    )


def forward(held, operand, code, data):
    m = machine.machine(FORK)
    assert len(data) <= 0x2000
    target = VERIFIER if code is None else TARGET
    caller = forwarder(target, operand)
    accounts = accounts_with(code)
    accounts[FORWARDER] = (1, 0, caller)
    # What the caller uses before the call: its instructions, the memory,
    # and the copy of the call data.
    before = 2 + 3 + 3 + 2 + 2 + 2 + 3 + 3 * words(len(data))
    before += 3 * words(0x2000) + words(0x2000) ** 2 // 512
    before += 3 + 2 + 2 + 2 + 3 + 3
    state = machine.new_state(m, accounts)
    frame, watch = run_frame(
        m, state, FORWARDER, caller, data, before + held, static=True,
        warm=(target, VERIFIER),
    )
    assert watch.held[:1] == [held], (watch.held, held)
    children = [f for f in watch.frames if f["depth"] == 1]
    child = children[0] if children else None
    output = bytes(frame.output)
    return "\t".join([
        machine.status_of(frame.error),
        str(int.from_bytes(output[32:64], "big")) if output else "-",
        str(int.from_bytes(output[64:96], "big")) if output else "-",
        tohex(output[:32]),
        show(watch.held[0] if watch.held else None),
        show(child["gas"] if child else None),
        show(child["used"] if child else None),
        child["status"] if child else "-",
    ])


def answer(words):
    match words:
        case ["runtime"]:
            return tohex(RUNTIME)
        case ["initcode"]:
            return tohex(INITCODE)
        case ["codehash"]:
            return tohex(codehash())
        case ["addresses"]:
            return tohex(VERIFIER) + "\t" + tohex(TARGET)
        case ["init", fork, value, gas, static, appended, data]:
            return init(
                fork, int(value), int(gas), static == "1", unhex(appended),
                unhex(data),
            )
        case ["create", how, salt, value, gas, appended, data]:
            return create(
                how, unhex(salt), int(value), int(gas), unhex(appended),
                unhex(data),
            )
        case ["hash", code]:
            return hash_of(code_of(code))
        case ["forward", held, operand, code, data]:
            return forward(
                int(held), int(operand), None if code == "-" else unhex(code),
                unhex(data),
            )
    return evm.answer(words)


if __name__ == "__main__":
    common.serve(answer)
