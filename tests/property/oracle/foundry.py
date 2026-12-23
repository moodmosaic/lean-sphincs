"""The vectors of the Foundry test, and the same vectors made again by
evm/sphincs.py."""

# evm/test/LeanSphincs.t.sol holds signatures that the verifier accepts and
# signatures that it refuses.  evm/gen.py made them with sphincs.py, and
# scripts/check.py made them again at every run, until #120 removed the
# generator: since then they are bytes in the test.
#
# `remade` signs them again.  It is `sources` of evm/gen.py at 27c690a where
# that function signs: the same seeds, the same messages, the same calls of
# sphincs.py in the same order, without its checks of what it made.

import os
import re

import common
from common import sphincs

N, K, A, V, T = sphincs.N, sphincs.K, sphincs.A, sphincs.V, sphincs.T
LAYERS = sphincs.LAYERS
TEST = os.path.join(common.ROOT, "evm", "test", "LeanSphincs.t.sol")


def read_vectors():
    """The vectors of the test: those it accepts and those it refuses, each
    `(label, pk, m, sig)`."""
    text = open(TEST).read()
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


def H(data):
    return sphincs.keccak256(data)


def message(tag, j):
    """40 bytes of hashes: message `j` (bytes) of the series `tag`."""
    return (H(tag + j) + H(tag + b", end" + j))[: sphincs.MSG_LEN]


def sign_all():
    """Every vector, `label: (pk, m, sig)`, in the order of the generator."""
    made = {}
    # Accepted: signatures of two keys, two messages each.
    for key, seed in enumerate((bytes([9]) * 32, bytes([7]) * 32)):
        pk, sk = sphincs.keygen(seed, sphincs.STANDARD)
        for j in (2 * key, 2 * key + 1):
            m = message(b"message", bytes([j]))
            sig = sphincs.sign(sk, m)
            made["python_key%d_%d" % (key, j)] = (pk, m, sig)

    # Refused: of the second key and its last message.
    S, P, prf, root, b, kept, surrogates = sk
    # Each layer signed again at a digit sum next to the target.
    index, indices = sphincs.digest(sig[:N], P, root, m)
    at = N + K * (A + 1) * N
    M = sphincs.fors_pk_from_sig(
        P, *sphincs.position(index, 0), indices, sig[N:at]
    )
    for layer, height in enumerate(LAYERS):
        tree, leaf = sphincs.position(index, layer)
        starts = sphincs.wots_secrets(P, S, layer, tree, leaf)

        def resigned(total, c):
            """The signature, this layer signed again at the first counter
            from `c` whose digits sum to `total`."""
            while True:
                x = sphincs.digits(P, layer, tree, leaf, M, sphincs.be32(c))
                if sum(x) == total:
                    break
                c += 1
            wots = sphincs.be32(c) + b"".join(
                sphincs.chain(P, layer, tree, leaf, i, starts[i], 0, x[i])
                for i in range(V)
            )
            return sig[:at] + wots + sig[at + len(wots) :]

        for name, total in (("below", T - 1), ("above", T + 1)):
            label = "python_sum_%s_layer%d" % (name, layer)
            made[label] = (pk, m, resigned(total, 0))
        if layer == 0:
            # Accepted: the bottom layer at the next counter after the
            # signer's, and at the first from 0xfedcba98.
            own = int.from_bytes(sig[at : at + 4], "big")
            made["python_second_counter"] = (pk, m, resigned(T, own + 1))
            spread = resigned(T, 0xFEDCBA98)
            label = "python_counter_" + spread[at : at + 4].hex()
            made[label] = (pk, m, spread)
        wots = sig[at : at + 4 + V * N]
        M = sphincs.wots_pk_from_sig(P, layer, tree, leaf, M, wots)
        at += len(wots)
        M = sphincs.climb(
            M,
            leaf,
            sphincs.chunks(sig[at : at + height * N], N),
            sphincs.tree_node(P, layer, tree),
        )
        at += height * N
    # Signed as the key whose root differs in one bit: a bit in every byte
    # of the root, and its last.
    bits = {8 * byte + byte % 8 for byte in range(N)} | {8 * N - 1}
    for bit in sorted(bits):
        other = (int.from_bytes(root, "big") ^ (1 << bit)).to_bytes(N, "big")
        forged = sphincs.sign((S, P, prf, other, b, kept, surrogates), m)
        made["python_root_bit%d" % bit] = (P + other, m, forged)

    # Accepted: keys of one top leaf, at leaves of 2^10 or more.
    S_top = bytes([11]) * 32
    o = sphincs.shake256(
        sphincs.TAG
        + bytes(N - 12)
        + bytes([sphincs.AUTOMATED])
        + sphincs.adrs(0, 0, sphincs.KEYS)
        + S_top,
        N + 32,
    )
    P_top, prf_top = o[:N], o[N:]
    surrogates_top = sphincs.secrets(
        P_top, S_top, LAYERS[2], sphincs.adrs(2, 0, sphincs.SURROGATE)
    )
    mod, mask = 2 ** (8 * N), (1 << LAYERS[2]) - 1
    md = (K * A + 7) // 8
    tb = (sum(LAYERS[1:]) + 7) // 8
    for target in (0xFFFFF, 0xAA555, 0x55AAA, 0x80000):
        m_top = message(b"top", target.to_bytes(4, "big"))
        root_top = sphincs.climb(
            sphincs.wots_pk(P_top, S_top, 2, 0, target),
            target,
            surrogates_top,
            sphincs.tree_node(P_top, 2, 0),
        )
        pk_top = P_top + root_top
        suffix = P_top + root_top + sphincs.FRAME + m_top
        R0 = int.from_bytes(
            H(prf_top + P_top + sphincs.FRAME + m_top)[:N], "big"
        )
        i = 0
        while True:
            R = ((R0 + i) % mod).to_bytes(N, "big")
            top = int.from_bytes(H(R + suffix)[md : md + tb], "big")
            if (top >> LAYERS[1]) & mask == target:
                break
            i += 1
        index, indices = sphincs.digest(R, P_top, root_top, m_top)
        M, fors = sphincs.fors_sign(
            P_top, S_top, *sphincs.position(index, 0), indices
        )
        sig_top = R + fors
        for layer in range(3):
            tree, leaf = sphincs.position(index, layer)
            sig_top += sphincs.wots_sign(P_top, S_top, layer, tree, leaf, M)
            if layer < 2:
                leaves = [
                    sphincs.wots_pk(P_top, S_top, layer, tree, j)
                    for j in range(2 ** LAYERS[layer])
                ]
                levels = sphincs.merkle(
                    leaves, sphincs.tree_node(P_top, layer, tree)
                )
                path = [
                    levels[z][(leaf >> z) ^ 1] for z in range(LAYERS[layer])
                ]
                M = levels[-1][0]
            else:
                path = surrogates_top
            sig_top += b"".join(path)
        made["python_top_leaf_%05x" % target] = (pk_top, m_top, sig_top)
    return made


MADE = None


def remade():
    """The vectors that sphincs.py makes, signed once for the process."""
    global MADE
    if MADE is None:
        MADE = sign_all()
    return MADE


def find(label):
    """The vector made again under a label of the test, or None.

    The label of the vector at a high counter ends in that counter, which
    the generator read from the signature it had made: that vector is found
    by the rest of its label."""
    made = remade()
    if label in made:
        return made[label]
    prefix = "python_counter_"
    if label.startswith(prefix):
        for name, vector in made.items():
            if name.startswith(prefix):
                return vector
    return None
