"""wallet/key_derivation.py, and the derivation of wallet/key-derivation.md
written again from what that document cites."""

#     seed <phrase> <passphrase>     The seed B of `key_derivation.bip39_seed`,
#                                    or `refused` when it raises ValueError.
#     bip39 <phrase> <passphrase>    `<B> <words> <phrase> <passphrase>`: the
#                                    seed of BIP-39, the words of the phrase
#                                    after NFKD, and whether NFKD changes the
#                                    phrase and the passphrase, 0 or 1 each.
#     nodes <B> <account> <index>    `<k>:<c>` of the root and of each level
#                                    of the path, joined by `,`, as
#                                    `key_derivation.derive` gives them on
#                                    `path_of`; then `key_derivation.seed`.
#                                    `refused` when either raises ValueError.
#     chain <B> <account> <index>    The same nodes and S by the chain of the
#                                    document, or `refused` for a path that it
#                                    has not.
#     constants                      `<name>=<value>` each: the master key
#                                    string and the scheme number of the code,
#                                    and the CRC-32 that the document derives
#                                    the number from.
#     document                       `<name>=<0 or 1>` each: a value of the
#                                    test vectors, made here by the chain, is
#                                    in the text of the document.
#
# A phrase and a passphrase are the UTF-8 bytes of the text in hexadecimal, `-`
# for none.  Other bytes are in hexadecimal.  An account and an index are
# numbers in decimal.
#
# The chain here is written from BIP-39, section "From mnemonic to seed", and
# from section 1 of wallet/key-derivation.md, which is SLIP-0010's hardened
# step for a key that is a byte string.  PBKDF2 is RFC 8018's, written out over
# HMAC-SHA512, with one block of output.  It shares no line with
# wallet/key_derivation.py, and takes the path and the master key string from
# the document.

import hmac
import importlib.util
import os
import sys
import unicodedata

# The interpreter runs isolated, so the directory of this file is not on the
# path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import common  # noqa: E402
from common import sphincs, tohex, unhex  # noqa: E402

WALLET = os.path.join(common.ROOT, "wallet")
spec = importlib.util.spec_from_file_location(
    "key_derivation", os.path.join(WALLET, "key_derivation.py")
)
key_derivation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(key_derivation)

# Section 1 and section 2 of the document.
MASTER = bytes.fromhex("6c 65 61 6e 53 50 48 49 4e 43 53 20 73 65 65 64")
PURPOSE, SCHEME, FIXED = 44, 1272979177, 0
WORDS = 24


def hmac_sha512(key, data):
    return hmac.digest(key, data, "sha512")


def pbkdf2(password, salt, rounds):
    """The first block of PBKDF2 with HMAC-SHA512: 64 bytes."""
    u = hmac_sha512(password, salt + (1).to_bytes(4, "big"))
    out = int.from_bytes(u, "big")
    for _ in range(rounds - 1):
        u = hmac_sha512(password, u)
        out ^= int.from_bytes(u, "big")
    return out.to_bytes(64, "big")


def nfkd(text):
    return unicodedata.normalize("NFKD", text)


def bip39(phrase, passphrase):
    """The seed of a mnemonic sentence and a passphrase, as BIP-39 has it."""
    password = nfkd(phrase).encode("utf-8")
    salt = b"mnemonic" + nfkd(passphrase).encode("utf-8")
    return pbkdf2(password, salt, 2048)


def chain(B, account, index):
    """The nodes of the path of an account and an index: (k, c) of the root
    and of each of the five levels.  None for a path that the document has
    not: an account or an index that is not below 2^31."""
    if not (0 <= account < 2**31 and 0 <= index < 2**31):
        return None
    i = hmac_sha512(MASTER, B)
    nodes = [(i[:32], i[32:])]
    for level in (PURPOSE, SCHEME, account, FIXED, index):
        k, c = nodes[-1]
        data = b"\x00" + k + (2**31 + level).to_bytes(4, "big")
        i = hmac_sha512(c, data)
        nodes.append((i[:32], i[32:]))
    return nodes


def crc32(data):
    """The CRC-32 of zlib, bit by bit."""
    crc = 0xFFFFFFFF
    for byte in data:
        crc ^= byte
        for _ in range(8):
            crc = (crc >> 1) ^ (0xEDB88320 if crc & 1 else 0)
    return crc ^ 0xFFFFFFFF


def show(nodes, S):
    return ",".join(f"{k.hex()}:{c.hex()}" for k, c in nodes) + "\t" + S.hex()


def text(word):
    return unhex(word).decode("utf-8")


# The test vectors of section 6: the phrases and the passphrases are the
# document's, and every value is made here by the chain.

ABANDON = " ".join(["abandon"] * 23 + ["art"])
GLORY = (
    "glory promote mansion idle axis finger extra february uncover one trip "
    "resource lawn turtle enact monster seven myth punch hobby comfort wild "
    "raise skin"
)


def public_key(S):
    return sphincs.keygen(S, sphincs.STANDARD)[0]


def document():
    path = os.path.join(WALLET, "key-derivation.md")
    held = open(path).read()
    made = {}
    B = bip39(ABANDON, "")
    nodes = chain(B, 0, 0)
    made["1: B, first half"] = B[:32]
    made["1: B, second half"] = B[32:]
    made["1: root k"] = nodes[0][0]
    made["1: root c"] = nodes[0][1]
    for depth, level in enumerate(("44'", "scheme", "account", "fixed"), 1):
        made[f"1: k, {level}"] = nodes[depth][0]
    made["1: S"] = nodes[5][0]
    made["1: public key"] = public_key(nodes[5][0])
    made["1: S of account 1, index 0"] = chain(B, 1, 0)[5][0]
    made["1: S of account 0, index 1"] = chain(B, 0, 1)[5][0]
    B = bip39(ABANDON, "TREZOR")
    S = chain(B, 0, 0)[5][0]
    made["2: B, first half"] = B[:32]
    made["2: B, second half"] = B[32:]
    made["2: S"] = S
    made["2: public key"] = public_key(S)
    S = chain(bip39(GLORY, ""), 0, 0)[5][0]
    made["3: S"] = S
    made["3: public key"] = public_key(S)
    found = {name: value.hex() in held for name, value in made.items()}
    # What the document says of the path and of the master key string.
    words = " ".join(
        f"{2**31 + level:08X}" for level in (PURPOSE, SCHEME, 0, FIXED, 0)
    )
    found["the five path words"] = words in held
    found["the scheme number"] = str(crc32(b"leanSPHINCS")) in held
    found["the scheme number, in hexadecimal"] = (
        f"0x{crc32(b'leanSPHINCS'):08X}" in held
    )
    found["the bytes of the master key string"] = (
        b"leanSPHINCS seed".hex(" ") in held
    )
    return "\t".join(f"{name}={int(ok)}" for name, ok in found.items())


def answer(words):
    match words:
        case ["seed", phrase, passphrase]:
            try:
                B = key_derivation.bip39_seed(text(phrase), text(passphrase))
            except ValueError:
                return "refused"
            return tohex(B)
        case ["bip39", phrase, passphrase]:
            phrase, passphrase = text(phrase), text(passphrase)
            return "\t".join([
                tohex(bip39(phrase, passphrase)),
                str(len(nfkd(phrase).split())),
                str(int(nfkd(phrase) != phrase)),
                str(int(nfkd(passphrase) != passphrase)),
            ])
        case ["nodes", B, account, index]:
            account, index = int(account), int(index)
            try:
                path = key_derivation.path_of(account, index)
                nodes = key_derivation.derive(unhex(B), path)
                S = key_derivation.seed(unhex(B), account, index)
            except ValueError:
                return "refused"
            return show(nodes, S)
        case ["chain", B, account, index]:
            nodes = chain(unhex(B), int(account), int(index))
            return "refused" if nodes is None else show(nodes, nodes[5][0])
        case ["constants"]:
            found = {
                "label": key_derivation.LABEL.hex(),
                "master": MASTER.hex(),
                "scheme": key_derivation.SCHEME,
                "crc32": crc32(b"leanSPHINCS"),
                "number": SCHEME,
            }
            return "\t".join(
                f"{name}={value}" for name, value in found.items()
            )
        case ["document"]:
            return document()
    return "error unknown command"


if __name__ == "__main__":
    common.serve(answer)
