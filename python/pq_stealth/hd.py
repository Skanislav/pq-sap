"""Hierarchical (BIP-39 rooted) derivation of the recipient seed triplet.

Today a recipient identity is three independent 32-byte seeds — ``zeta``
(ML-DSA key expansion), ``kem_d`` and ``kem_z`` (ML-KEM keygen), see
:func:`pq_stealth.meta.gen_meta_address`. They are drawn at random and stored
as-is (the demo keeps them as hex in ``localStorage``). This module replaces
the *draw* with a *path*: one BIP-39 mnemonic roots a tree, and every identity
is ``derive_recipient_seeds(root, "m/5564h/0h/0h")``.

Nothing downstream moves. The three seeds are still 32 bytes each, still feed
the same FIPS 203/204 keygen, and the meta-address, announcement, view tag and
vectors are byte-identical to a hand-supplied triplet. This is wallet-layer
key management, not scheme behaviour: it sits next to D-024's decision that the
ERC covers key exchange and derivation, not credential storage.

Derivation
----------
::

    bip39_seed  = PBKDF2-HMAC-SHA512(NFKD(mnemonic), "mnemonic"||NFKD(pass), 2048, 64)
    root        = HKDF-SHA256(ikm=bip39_seed, salt="pq-stealth/hd/v0", info="root", 32)
    node(path)  = HKDF-SHA256(ikm=node(parent), salt="pq-stealth/hd/v0/segment",
                              info=ASCII("<index>h"), 32)        # per segment
    seed(role)  = HKDF-SHA256(ikm=node, salt="pq-stealth/hd/v0/role",
                              info=role label, 32)

Why HKDF segments and not BIP-32

* There is no group action to exploit. ML-KEM and ML-DSA keygen take a seed,
  not a scalar, so no ``parent_pub + f(i)`` trick exists: every segment needs
  the parent secret. That is why every index MUST carry the hardened marker —
  a non-hardened index here would be a lie, not a feature.
* Because children are PRF outputs, one path's spend seed is not reachable
  from another path's node, and a caller can be handed a *subtree* node
  (``m/5564h/0h``) without gaining access to ``m/5564h/1h``. That subtree node
  is a full *spending* delegation: it derives every ``spend/*`` role below it,
  not only the viewing seeds. Watch-only access means handing over the
  ``view/kem-d``/``view/kem-z`` secrets of each identity, never a node.

Path grammar: ``m`` followed by one or more ``<index>h`` segments, index a
u32 written in decimal without leading zeros. ``5564`` is the registered coin
type for this scheme (ERC-5564), ``account`` groups identities per wallet
origin, and the remaining indices are free — typically ``m/5564h/<account>h/<n>h``.

Role labels are part of the derivation, so an ML-DSA-65 spend seed and an
ML-DSA-44 spend seed for the same path are different 32-byte values; reusing
one profile's seed under another's parameter set would otherwise silently
produce a valid-but-unintended key.

The secp256k1 spend seed (classical hybrid) must be a valid scalar in
``[1, n-1]``. It is derived with a rejection counter that is itself derived
(``info = label || be32(counter)``), so the result stays a pure function of
``(root, path)`` and needs no stored state.

Scope: this module never touches the network, never logs secrets, and never
stores anything. Persistence is the caller's problem. A mnemonic in
``localStorage`` is exactly as exposed as three hex seeds; the wins are
transcription error resistance, a single backup string, and per-identity
derivation.
"""

from __future__ import annotations

import hashlib
import hmac
import pathlib
import re
import unicodedata
from dataclasses import dataclass

# --------------------------------------------------------------------------
# BIP-39 (English wordlist)
# --------------------------------------------------------------------------
_WORDLIST_PATH = pathlib.Path(__file__).with_name("data") / "bip39_english.txt"


def _load_wordlist() -> tuple[str, ...]:
    words = tuple(_WORDLIST_PATH.read_text(encoding="ascii").split())
    if len(words) != 2048:
        raise RuntimeError(f"BIP-39 wordlist must hold 2048 words, got {len(words)}")
    return words


WORDLIST = _load_wordlist()
_WORD_INDEX = {w: i for i, w in enumerate(WORDLIST)}

VALID_ENTROPY_BYTES = (16, 20, 24, 28, 32)  # 128..256 bits in 32-bit steps
PBKDF2_ITERATIONS = 2048


def entropy_to_mnemonic(entropy: bytes) -> str:
    """BIP-39 encode: entropy (16/20/24/28/32 bytes) -> space-separated words."""
    if len(entropy) not in VALID_ENTROPY_BYTES:
        raise ValueError(
            f"entropy must be 16, 20, 24, 28 or 32 bytes, got {len(entropy)}"
        )
    checksum_bits = len(entropy) * 8 // 32
    checksum = hashlib.sha256(entropy).digest()[0] >> (8 - checksum_bits)
    bits = int.from_bytes(entropy, "big") << checksum_bits | checksum
    total_bits = (len(entropy) * 8 + checksum_bits) // 11
    return " ".join(
        WORDLIST[(bits >> (11 * (total_bits - 1 - i))) & 0x7FF]
        for i in range(total_bits)
    )


def mnemonic_to_entropy(mnemonic: str) -> bytes:
    """BIP-39 decode, verifying the checksum. Raises on any malformed phrase."""
    words = unicodedata.normalize("NFKD", mnemonic).split()
    if len(words) not in (12, 15, 18, 21, 24):
        raise ValueError(f"mnemonic must be 12/15/18/21/24 words, got {len(words)}")
    try:
        bits = 0
        for w in words:
            bits = bits << 11 | _WORD_INDEX[w]
    except KeyError as exc:
        raise ValueError(
            f"word {exc.args[0]!r} is not in the BIP-39 wordlist"
        ) from None
    total_bits = len(words) * 11
    checksum_bits = total_bits // 33
    entropy_bits = total_bits - checksum_bits
    entropy = (bits >> checksum_bits).to_bytes(entropy_bits // 8, "big")
    expected = hashlib.sha256(entropy).digest()[0] >> (8 - checksum_bits)
    if bits & ((1 << checksum_bits) - 1) != expected:
        raise ValueError("mnemonic checksum does not match")
    return entropy


def mnemonic_to_seed(mnemonic: str, passphrase: str = "") -> bytes:
    """BIP-39 seed derivation: 64 bytes, PBKDF2-HMAC-SHA512, 2048 rounds.

    The passphrase is an optional second factor. It is *not* a strong one: with
    2048 rounds an attacker who has the words guesses it cheaply. Treat it as
    "protects against a lost paper backup", never as a security boundary.
    """
    mnemonic_to_entropy(mnemonic)  # reject invalid phrases before deriving
    # Hash the canonical single-space phrase: the decoder above accepts any
    # whitespace, so hashing the raw string would turn a stray double space or
    # trailing newline into a different, silently valid identity.
    words = unicodedata.normalize("NFKD", mnemonic).split()
    password = " ".join(words).encode("utf-8")
    salt = "mnemonic" + unicodedata.normalize("NFKD", passphrase)
    return hashlib.pbkdf2_hmac(
        "sha512", password, salt.encode("utf-8"), PBKDF2_ITERATIONS, dklen=64
    )


# --------------------------------------------------------------------------
# HKDF-SHA256 tree
# --------------------------------------------------------------------------
_ROOT_SALT = b"pq-stealth/hd/v0"
_ROOT_INFO = b"root"
_SEGMENT_SALT = b"pq-stealth/hd/v0/segment"
_ROLE_SALT = b"pq-stealth/hd/v0/role"

COIN_TYPE = 5564  # ERC-5564 — the scheme's coin type in this tree

SEGMENT_BYTES = 32
ROOT_BYTES = 32


def _hkdf(ikm: bytes, salt: bytes, info: bytes, length: int) -> bytes:
    """RFC 5869 HKDF-SHA256 (extract-then-expand)."""
    prk = hmac.new(salt, ikm, hashlib.sha256).digest()
    okm, block, counter = bytearray(), b"", 1
    while len(okm) < length:
        block = hmac.new(prk, block + info + bytes([counter]), hashlib.sha256).digest()
        okm += block
        counter += 1
    return bytes(okm[:length])


_PATH_RE = re.compile(r"^m(?:/(?:0|[1-9][0-9]{0,9})h)+$")


def parse_path(path: str) -> tuple[int, ...]:
    """Parse ``m/5564h/0h/0h`` into its indices. Every segment MUST be hardened.

    Non-hardened segments are rejected rather than silently treated as
    hardened: no public derivation exists for these keys, so the marker
    carries no information and accepting both spellings would only let two
    paths collide on one key.
    """
    if not isinstance(path, str) or not _PATH_RE.fullmatch(path):
        raise ValueError(
            f"invalid derivation path {path!r}: expected m/<index>h/<index>h/..."
        )
    indices = tuple(int(seg[:-1]) for seg in path.split("/")[1:])
    for i, index in enumerate(indices):
        if index > 0xFFFFFFFF:
            raise ValueError(f"segment {i} of {path!r} exceeds u32")
    return indices


def format_path(indices: tuple[int, ...]) -> str:
    """Inverse of :func:`parse_path`."""
    if not indices:
        raise ValueError("a derivation path needs at least one segment")
    return "m" + "".join(f"/{i}h" for i in indices)


def root_from_seed(seed: bytes) -> bytes:
    """Tree root (32 B) from a 64-byte BIP-39 seed (or any 32..64-byte secret).

    A caller that already holds high-entropy secret material — a hardware
    wallet's seed, an SSS share, a KMS-wrapped blob — can bypass BIP-39 and
    start here.
    """
    if len(seed) < 32:
        raise ValueError("seed must be at least 32 bytes")
    return _hkdf(seed, _ROOT_SALT, _ROOT_INFO, ROOT_BYTES)


def root_from_mnemonic(mnemonic: str, passphrase: str = "") -> bytes:
    """BIP-39 mnemonic (and optional passphrase) -> tree root."""
    return root_from_seed(mnemonic_to_seed(mnemonic, passphrase))


def derive_node(root: bytes, path: str) -> bytes:
    """Walk the tree to ``path`` and return that node's 32-byte secret.

    Each segment hashes the parent node with *only* that segment's own index as
    ``info``, so the function is composable: ``derive_node(derive_node(root, p),
    q) == derive_node(root, p + q)``, as pinned by the subtrees section of
    ``vectors/v0/hd_vectors.json``. A node carries spend authority for every
    identity below it, so it must never be handed to a scan-only device; give
    such a device the per-identity viewing seeds instead.
    """
    if len(root) != ROOT_BYTES:
        raise ValueError(f"root must be {ROOT_BYTES} bytes, got {len(root)}")
    node = root
    for index in parse_path(path):
        node = _hkdf(node, _SEGMENT_SALT, f"{index}h".encode("ascii"), SEGMENT_BYTES)
    return node


def derive_role_secret(node: bytes, role: str) -> bytes:
    """Derive one 32-byte secret for ``role`` from a node secret.

    Roles are domain-separated by label, so different schemes cannot collide
    on one path even when they consume a seed of the same size.
    """
    if len(node) != SEGMENT_BYTES:
        raise ValueError(f"node must be {SEGMENT_BYTES} bytes, got {len(node)}")
    if not isinstance(role, str) or not _ROLE_RE.fullmatch(role):
        raise ValueError(f"unknown role {role!r}: expected '<group>/<name>'")
    return _hkdf(node, _ROLE_SALT, role.encode("ascii"), SEGMENT_BYTES)


# --------------------------------------------------------------------------
# Roles
# --------------------------------------------------------------------------
#: Role labels are hashed into the derivation, so their spelling is a
#: compatibility surface: lowercase ASCII, one slash, no whitespace.
_ROLE_RE = re.compile(r"^[a-z0-9][a-z0-9-]*/[a-z0-9][a-z0-9-]*$")

#: Spend seeds, one per signature parameter set. The scheme name is in the
#: label on purpose: ML-DSA-44 and ML-DSA-65 expand the same 32-byte seed into
#: different keys, and a wallet migrating profiles must not carry one over.
SPEND_ROLE_ML_DSA_65 = "spend/ml-dsa-65"
SPEND_ROLE_ML_DSA_44 = "spend/ml-dsa-44"
SPEND_ROLE_SECP256K1 = "spend/secp256k1"

#: Viewing (ML-KEM) seeds, shared by every spending profile: the viewing key
#: is the same ML-KEM keygen regardless of how the address is authorized.
VIEW_ROLE_KEM_D = "view/kem-d"
VIEW_ROLE_KEM_Z = "view/kem-z"

DEFAULT_PATH = f"m/{COIN_TYPE}h/0h/0h"


@dataclass(frozen=True)
class RecipientSeeds:
    """The triplet the rest of the package already consumes.

    ``zeta`` feeds :func:`pq_stealth.meta.gen_meta_address` (Construction A) or
    :func:`pq_stealth.profiles.gen_ml_dsa_recipient`; ``kem_d``/``kem_z`` feed
    the ML-KEM keygen behind the viewing key. Field names match
    ``ui/src/lib/keygen.ts``'s ``RecipientSeeds`` so the TS mirror is a
    mechanical port.
    """

    zeta: bytes
    kem_d: bytes
    kem_z: bytes

    @property
    def kemD(self) -> bytes:
        return self.kem_d

    @property
    def kemZ(self) -> bytes:
        return self.kem_z


def derive_recipient_seeds(
    root: bytes,
    path: str = DEFAULT_PATH,
    spend_role: str = SPEND_ROLE_ML_DSA_65,
) -> RecipientSeeds:
    """Derive the (spend, view-d, view-z) triplet for one identity.

    Deterministic in ``(root, path, spend_role)``. The caller then runs the
    existing keygen, so the resulting meta-address is whatever the literal
    seeds would have produced.
    """
    node = derive_node(root, path)
    return RecipientSeeds(
        zeta=derive_role_secret(node, spend_role),
        kem_d=derive_role_secret(node, VIEW_ROLE_KEM_D),
        kem_z=derive_role_secret(node, VIEW_ROLE_KEM_Z),
    )


def derive_secp256k1_secret(node: bytes, label: str = SPEND_ROLE_SECP256K1) -> bytes:
    """A secp256k1 spending secret in ``[1, n-1]`` for the classical hybrid.

    Derived with a rejection counter (``info = label || be32(counter)``) so the
    value stays a pure function of the node; no state is stored and no other
    role's bytes are consumed. The retry probability is ~2^-128 per attempt.
    """
    if len(node) != SEGMENT_BYTES:
        raise ValueError(f"node must be {SEGMENT_BYTES} bytes, got {len(node)}")
    if not isinstance(label, str) or not _ROLE_RE.fullmatch(label):
        raise ValueError(f"unknown role {label!r}: expected '<group>/<name>'")
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    for counter in range(0x100000000):
        candidate = _hkdf(
            node, _ROLE_SALT, label.encode("ascii") + counter.to_bytes(4, "big"),
            SEGMENT_BYTES,
        )
        value = int.from_bytes(candidate, "big")
        if 1 <= value < n:
            return candidate
    raise RuntimeError("secp256k1 rejection sampling exhausted its counter space")


@dataclass(frozen=True)
class ClassicalSeeds:
    """Classical-hybrid triplet, mirroring ``ui/src/lib/classical.ts``."""

    spend_seed: bytes
    kem_d: bytes
    kem_z: bytes

    @property
    def spendSeed(self) -> bytes:
        return self.spend_seed


def derive_classical_seeds(root: bytes, path: str = DEFAULT_PATH) -> ClassicalSeeds:
    """Derive the classical-hybrid triplet for one identity (secp256k1 spend)."""
    node = derive_node(root, path)
    return ClassicalSeeds(
        spend_seed=derive_secp256k1_secret(node),
        kem_d=derive_role_secret(node, VIEW_ROLE_KEM_D),
        kem_z=derive_role_secret(node, VIEW_ROLE_KEM_Z),
    )


def generate_mnemonic(strength_bits: int = 256, entropy: bytes | None = None) -> str:
    """Fresh mnemonic from ``os.urandom`` (or from caller-supplied entropy).

    256 bits -> 24 words is the default; 128 bits (12 words) is the BIP-39
    floor and is below ML-DSA-65's security level, so it is a deliberate
    downgrade, not a convenience.
    """
    if entropy is None:
        if strength_bits not in (128, 160, 192, 224, 256):
            raise ValueError("strength_bits must be 128, 160, 192, 224 or 256")
        import os

        entropy = os.urandom(strength_bits // 8)
    return entropy_to_mnemonic(entropy)
