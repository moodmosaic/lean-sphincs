"""The Python execution specs (EELS) at a fork: accounts, a frame of code, a
transaction, and what a tracer sees of a run."""

# The specs keep one package for each fork, of the same shape: `machine`
# gives the modules of one by its name.  A frame is run by `process_message`,
# which is what a call instruction and a transaction both come down to, and a
# transaction by `process_transaction`, with its signature, its intrinsic gas
# and its refund.
#
# `Watch` is a tracer of the specs.  It keeps, for a run: the instruction at
# which each frame stopped, the gas with which each frame started, the gas
# that a frame held before each instruction that starts another, and the gas
# used by the first frame when it reached given program counters.

import dataclasses
import functools
import importlib
import pkgutil

import coincurve
import ethereum.forks
from ethereum import trace
from ethereum_types.bytes import Bytes0, Bytes20, Bytes32
from ethereum_types.numeric import U64, U256, Uint

import common

CALLER = bytes.fromhex("ca" * 20)
GAS = 30_000_000
# The secret key of the account that sends a transaction, and that account.
SECRET = bytes([7]) * 32
CHAIN = 1
PRICE = 10


class Machine:
    """The modules of one fork of the specs."""

    def __init__(self, name):
        base = "ethereum.forks." + name
        self.name = name
        self.fork = importlib.import_module(base + ".fork")
        self.vm = importlib.import_module(base + ".vm")
        self.interpreter = importlib.import_module(base + ".vm.interpreter")
        self.state = importlib.import_module(base + ".state")
        self.types = importlib.import_module(base + ".fork_types")
        self.exceptions = importlib.import_module(base + ".vm.exceptions")
        self.transactions = importlib.import_module(base + ".transactions")
        self.keccak = importlib.import_module(
            base + ".vm.instructions.keccak"
        )


@functools.cache
def machine(name):
    return Machine(name)


def forks():
    """The names of the forks that the specs hold, the oldest first: those
    that start at a block, then those that start at a time."""
    found = []
    for module in pkgutil.iter_modules(ethereum.forks.__path__):
        criteria = importlib.import_module(
            "ethereum.forks." + module.name
        ).FORK_CRITERIA
        timed = type(criteria).__name__ == "ByTimestamp"
        at = criteria.timestamp if timed else criteria.block_number
        found.append((timed, int(at), module.name))
    return [name for _, _, name in sorted(found)]


def build(cls, values):
    """An instance of a dataclass from the values it has fields for: a fork
    takes those of its own."""
    return cls(**{
        field.name: values[field.name] for field in dataclasses.fields(cls)
    })


def new_state(m, accounts):
    """A state of `accounts`: each address with its nonce, balance, code."""
    state = m.state.State()
    for address, (nonce, balance, code) in accounts.items():
        m.state.set_account(
            state,
            Bytes20(address),
            m.types.Account(Uint(nonce), U256(balance), bytes(code)),
        )
    return state


def environments(m, state, gas=GAS, origin=CALLER):
    """A block and a transaction for a frame to run in."""
    transient = getattr(m.state, "TransientStorage", dict)
    values = {
        "chain_id": U64(CHAIN),
        "state": state,
        "block_gas_limit": Uint(GAS),
        "block_hashes": [],
        "coinbase": Bytes20(bytes(20)),
        "number": Uint(1000),
        "time": U256(1_700_000_000),
        "base_fee_per_gas": Uint(7),
        "prev_randao": Bytes32(b"\x11" * 32),
        "difficulty": Uint(1),
        "excess_blob_gas": U64(0),
        "parent_beacon_block_root": Bytes32(b"\x22" * 32),
        "origin": Bytes20(origin),
        "gas_price": Uint(PRICE),
        "gas": Uint(gas),
        "access_list_addresses": set(),
        "access_list_storage_keys": set(),
        "transient_storage": transient(),
        "blob_versioned_hashes": (),
        "authorizations": (),
        "index_in_block": Uint(0),
        "tx_hash": None,
        "traces": [],
    }
    return (
        build(m.vm.BlockEnvironment, values),
        build(m.vm.TransactionEnvironment, values),
    )


def message(m, state, target, code, data, gas=GAS, value=0, static=False,
            warm=()):
    """A message from `CALLER` to `target`, which runs `code`."""
    block_env, tx_env = environments(m, state, gas)
    warm = {Bytes20(address) for address in (CALLER, target, *warm)}
    return build(m.vm.Message, {
        "block_env": block_env,
        "tx_env": tx_env,
        "caller": Bytes20(CALLER),
        "target": Bytes20(target),
        "current_target": Bytes20(target),
        "gas": Uint(gas),
        "value": U256(value),
        "data": bytes(data),
        "code_address": Bytes20(target),
        "code": bytes(code),
        "depth": Uint(0),
        "should_transfer_value": value > 0,
        "is_static": static,
        "accessed_addresses": warm,
        "accessed_storage_keys": set(),
        "disable_precompiles": False,
        "parent_evm": None,
    })


STARTS_A_FRAME = (
    "CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2",
)


class Watch:
    """A tracer: what the frames of a run did."""

    def __init__(self, marks=()):
        self.marks = set(marks)
        # The gas that the first frame had used at a marked program counter,
        # once for each time it came there.
        self.at = {}
        # For each frame, in the order they start: its depth, the gas it
        # started with, the gas it used, its last instruction, how it
        # stopped and the top of its stack then.
        self.frames = []
        # The gas that a frame held before an instruction that starts
        # another, in order.
        self.held = []
        # The instruction at which the last frame to stop had stopped.
        self.last = None
        # What halted a frame, and the program counter it halted at: for an
        # instruction that the fork has not, the place of its byte.
        self.error = None
        self.fault = None
        self.end = None
        self.seen = {}

    def __call__(self, evm, event):
        if isinstance(event, trace.OpStart):
            frame = self.seen.get(id(evm))
            if frame is None:
                frame = {
                    "depth": int(evm.message.depth),
                    "gas": int(evm.message.gas),
                    "used": None,
                    "last": None,
                    "status": None,
                    "top": None,
                }
                self.seen[id(evm)] = frame
                self.frames.append(frame)
            pc, name = int(evm.pc), event.op.name
            frame["last"] = (pc, name)
            if frame["depth"] == 0 and pc in self.marks:
                used = frame["gas"] - int(evm.gas_left)
                self.at.setdefault(pc, []).append(used)
            if name in STARTS_A_FRAME:
                self.held.append(int(evm.gas_left))
        elif isinstance(event, (trace.EvmStop, trace.OpException)):
            frame = self.seen.get(id(evm))
            if frame is not None:
                halted = isinstance(
                    event, trace.OpException
                ) and not is_revert(event.error)
                left = 0 if halted else int(evm.gas_left)
                frame["used"] = frame["gas"] - left
                frame["status"] = status_of(getattr(event, "error", None))
                frame["top"] = int(evm.stack[-1]) if evm.stack else None
                self.last = frame["last"]
            if isinstance(event, trace.OpException):
                self.error = event.error
                if not is_revert(event.error):
                    self.fault = int(evm.pc)
        elif isinstance(event, trace.TransactionEnd):
            self.end = event


def is_revert(error):
    return type(error).__name__ == "Revert"


def status_of(error):
    """`ok`, `revert`, or `halt` with the name of what stopped the frame."""
    if error is None:
        return "ok"
    if is_revert(error):
        return "revert"
    return "halt:" + type(error).__name__


def watched(run, watch=None, on_hash=None, m=None):
    """The answer of `run` under a tracer, with every input of KECCAK256 of
    the fork `m` handed to `on_hash`, which may answer in the hash's place."""
    old = trace.set_evm_trace(watch or trace.discard_evm_trace)
    real = m.keccak.keccak256 if on_hash else None

    def hashing(preimage):
        given = on_hash(bytes(preimage))
        return real(preimage) if given is None else given

    if on_hash:
        m.keccak.keccak256 = hashing
    try:
        return run()
    finally:
        trace.set_evm_trace(old)
        if on_hash:
            m.keccak.keccak256 = real


def substate_of(evm):
    """What a frame leaves besides its answer: logs, refund, deletions."""
    return (
        len(evm.logs),
        int(evm.refund_counter),
        len(evm.accounts_to_delete),
    )


def warmed(frame):
    """The addresses and the storage keys that a message or a frame holds as
    accessed.  A fork before Berlin keeps none."""
    return (
        set(getattr(frame, "accessed_addresses", ())),
        set(getattr(frame, "accessed_storage_keys", ())),
    )


# A transaction.


def address_of(secret):
    """The account of a secret key."""
    public = coincurve.PrivateKey(secret).public_key.format(compressed=False)
    return common.keccak256(public[1:])[12:]


SENDER = address_of(SECRET)


def created_by(sender, nonce):
    """The address that a creation by `sender` at `nonce` makes: the hash of
    the RLP list of the two.  The nonce is below 128."""
    assert nonce < 128
    item = bytes([nonce]) if nonce else b"\x80"
    return common.keccak256(b"\xd6\x94" + sender + item)[12:]


def created2_by(sender, salt, initcode):
    """The address that CREATE2 makes."""
    return common.keccak256(
        b"\xff" + sender + salt + common.keccak256(initcode)
    )[12:]


def transaction(m, to, data, gas, value=0, nonce=0):
    """A legacy transaction of `SENDER`, not signed."""
    return m.transactions.LegacyTransaction(
        nonce=U256(nonce),
        gas_price=Uint(PRICE),
        gas=Uint(gas),
        to=Bytes0(b"") if to is None else Bytes20(to),
        value=U256(value),
        data=bytes(data),
        v=U256(0),
        r=U256(0),
        s=U256(0),
    )


def transact(m, state, to, data, gas, value=0, nonce=0, watch=None):
    """That transaction, signed and processed: the gas that the block counts
    for it, or the name of what refused it."""
    tx = transaction(m, to, data, gas, value, nonce)
    digest = m.transactions.signing_hash_155(tx, U64(CHAIN))
    signature = coincurve.PrivateKey(SECRET).sign_recoverable(
        bytes(digest), hasher=None
    )
    tx = dataclasses.replace(
        tx,
        r=U256(int.from_bytes(signature[:32], "big")),
        s=U256(int.from_bytes(signature[32:64], "big")),
        v=U256(35 + 2 * CHAIN + signature[64]),
    )
    block_env, _ = environments(m, state)
    output = m.vm.BlockOutput()
    try:
        watched(
            lambda: m.fork.process_transaction(
                block_env, output, tx, Uint(0)
            ),
            watch,
        )
    except Exception as error:  # A transaction that the block refuses.
        return None, type(error).__name__
    return int(output.block_gas_used), None
