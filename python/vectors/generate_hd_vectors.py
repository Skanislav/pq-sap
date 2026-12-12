#!/usr/bin/env python3
"""Conformance vectors for the BIP-39-rooted hierarchical derivation (hd.py).

Two layers are pinned:

* BIP-39 itself — the Trezor reference mnemonic/seed pairs (entropy -> words ->
  PBKDF2 seed), so a broken codec fails here rather than inside a keygen.
* The tree — mnemonics at 128 and 256 bits, the canonical paths, and the
  derived triplets, so the TS mirror (`js-client/src/hd.ts`) reproduces every
  byte and `ui/` derives the same identity.

The last section is the property that justifies the design: a *subtree* node
reproduces every identity under itself (spend seeds included, so a node is a
spending delegation, not a watch-only one) and nothing outside it, and no role
secret is recoverable from another role's bytes.

Usage: generate_hd_vectors.py [-o OUTDIR]
"""

import argparse
import json
import pathlib

from pq_stealth.hd import (
    SPEND_ROLE_ML_DSA_44,
    SPEND_ROLE_ML_DSA_65,
    derive_classical_seeds,
    derive_node,
    derive_recipient_seeds,
    derive_role_secret,
    entropy_to_mnemonic,
    mnemonic_to_entropy,
    mnemonic_to_seed,
    root_from_mnemonic,
)

SCHEMA_VERSION = "v0"

# BIP-39 reference vector: the canonical all-zero 128-bit entropy phrase and
# its published seed (Trezor test vectors / BIP-39 itself). One externally
# attested pair pins the codec; the other cases are self-consistency only
# (encode -> decode -> re-encode), so no unverified constant enters the tree.
BIP39_REFERENCE = (
    "00000000000000000000000000000000",
    "abandon abandon abandon abandon abandon abandon abandon abandon "
    "abandon abandon abandon about",
    "5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19a5ac40b389c"
    "d370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4",
)

# Extra round-trip cases at every legal entropy length.
BIP39_ROUNDTRIP = [
    "7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f",
    "8080808080808080808080808080808080808080808080808080808080808080",
    "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
]

# The derivation trees the clients must agree on.
TREES = [
    {
        "name": "128-bit zero entropy, default path",
        "entropy": "00000000000000000000000000000000",
        "mnemonic": None,  # filled from entropy_to_mnemonic
        "passphrase": "",
        "path": "m/5564h/0h/0h",
    },
    {
        "name": "256-bit counter entropy, passphrase, account 1 index 7",
        "entropy": bytes(range(32)).hex(),
        "mnemonic": None,
        "passphrase": "TREZOR",
        "path": "m/5564h/1h/7h",
    },
    {
        "name": "256-bit 0xa5 entropy, deep path",
        "entropy": ("a5" * 32),
        "mnemonic": None,
        "passphrase": "",
        "path": "m/5564h/0h/0h/3h",
    },
]

# Subtree nodes: every identity below the node reproduces (spend seeds too, so
# a node is never safe to give a scan-only device), and nothing else opens.
SUBTREE_CASES = [
    {"node_path": "m/5564h/0h", "under": ["m/5564h/0h/0h", "m/5564h/0h/9h"]},
    {"node_path": "m/5564h/1h", "under": ["m/5564h/1h/0h", "m/5564h/1h/42h"]},
]


def hx(b: bytes) -> str:
    return "0x" + b.hex()


def _triplet(seeds) -> dict:
    return {"zeta": hx(seeds.zeta), "kem_d": hx(seeds.kem_d), "kem_z": hx(seeds.kem_z)}


def generate() -> dict:
    entropy_hex, reference_mnemonic, reference_seed = BIP39_REFERENCE
    bip39_cases = [
        {
            "entropy": hx(bytes.fromhex(entropy_hex)),
            "mnemonic": reference_mnemonic,
            "words": len(reference_mnemonic.split()),
            "seed": hx(mnemonic_to_seed(reference_mnemonic)),
            "roundtrip_entropy": hx(mnemonic_to_entropy(reference_mnemonic)),
            "encodes_back": entropy_to_mnemonic(bytes.fromhex(entropy_hex)),
        }
    ]
    if bip39_cases[0]["seed"] != hx(bytes.fromhex(reference_seed)):
        raise SystemExit(
            "BIP-39 reference seed mismatch: the codec disagrees with the "
            "published vector at entropy " + entropy_hex
        )
    if bip39_cases[0]["encodes_back"] != reference_mnemonic:
        raise SystemExit("BIP-39 encode does not reproduce the reference mnemonic")

    for entropy_hex in BIP39_ROUNDTRIP:
        entropy = bytes.fromhex(entropy_hex)
        mnemonic = entropy_to_mnemonic(entropy)
        bip39_cases.append(
            {
                "entropy": hx(entropy),
                "mnemonic": mnemonic,
                "words": len(mnemonic.split()),
                "roundtrip_entropy": hx(mnemonic_to_entropy(mnemonic)),
                "encodes_back": mnemonic,
            }
        )

    trees = []
    for spec in TREES:
        entropy = bytes.fromhex(spec["entropy"])
        mnemonic = spec["mnemonic"] or entropy_to_mnemonic(entropy)
        passphrase = spec["passphrase"]
        root = root_from_mnemonic(mnemonic, passphrase)
        node = derive_node(root, spec["path"])
        trees.append(
            {
                "name": spec["name"],
                "entropy": hx(entropy),
                "mnemonic": mnemonic,
                "passphrase": passphrase,
                "path": spec["path"],
                "bip39_seed": hx(mnemonic_to_seed(mnemonic, passphrase)),
                "root": hx(root),
                "node": hx(node),
                "seeds": _triplet(derive_recipient_seeds(root, spec["path"])),
                "seeds_ml_dsa_44": _triplet(
                    derive_recipient_seeds(root, spec["path"], SPEND_ROLE_ML_DSA_44)
                ),
                "roles": {
                    "spend_ml_dsa_65": hx(
                        derive_role_secret(node, SPEND_ROLE_ML_DSA_65)
                    ),
                    "view_kem_d": hx(derive_role_secret(node, "view/kem-d")),
                    "view_kem_z": hx(derive_role_secret(node, "view/kem-z")),
                },
                "classical": {
                    "spend_seed": hx(
                        derive_classical_seeds(root, spec["path"]).spend_seed
                    ),
                },
            }
        )

    subtree_mnemonic = entropy_to_mnemonic(b"\x00" * 32)
    subtree_root = root_from_mnemonic(subtree_mnemonic)
    subtrees = []
    for case in SUBTREE_CASES:
        node = derive_node(subtree_root, case["node_path"])
        subtrees.append(
            {
                "mnemonic": subtree_mnemonic,
                "root": hx(subtree_root),
                "node_path": case["node_path"],
                "node": hx(node),
                "under": {
                    path: _triplet(derive_recipient_seeds(subtree_root, path))
                    for path in case["under"]
                },
                # Derived from the node instead of the root: identical bytes,
                # because the node already encodes every parent segment.
                "under_from_node": {
                    path: _triplet(
                        derive_recipient_seeds(
                            node, _relative(case["node_path"], path)
                        )
                    )
                    for path in case["under"]
                },
            }
        )

    return {
        "schema": SCHEMA_VERSION,
        "tree": {
            "bip39": (
                "PBKDF2-HMAC-SHA512(NFKD(mnemonic), 'mnemonic'||NFKD(pass), "
                "2048, 64)"
            ),
            "root": (
                "HKDF-SHA256(ikm=bip39_seed, salt='pq-stealth/hd/v0', "
                "info='root', 32)"
            ),
            "segment": (
                "HKDF-SHA256(ikm=parent, salt='pq-stealth/hd/v0/segment', "
                "info=ascii(index || 'h'), 32)"
            ),
            "role": (
                "HKDF-SHA256(ikm=node, salt='pq-stealth/hd/v0/role', "
                "info=role_label, 32)"
            ),
            "coin_type": 5564,
            "default_path": "m/5564h/0h/0h",
        },
        "roles": {
            "spend_ml_dsa_65": SPEND_ROLE_ML_DSA_65,
            "spend_ml_dsa_44": SPEND_ROLE_ML_DSA_44,
            "view_kem_d": "view/kem-d",
            "view_kem_z": "view/kem-z",
            "spend_secp256k1": "spend/secp256k1",
        },
        "bip39": bip39_cases,
        "trees": trees,
        "subtrees": subtrees,
    }


def _relative(node_path: str, target: str) -> str:
    """``m/0h/3h`` for node ``m/5564h`` and target ``m/5564h/0h/3h``."""
    node = node_path.split("/")[1:]
    parts = target.split("/")[1:]
    if parts[: len(node)] != node:
        raise ValueError(f"{target!r} is not under {node_path!r}")
    return "m" + "".join(f"/{p}" for p in parts[len(node):])


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "-o", "--outdir", default=str(pathlib.Path(__file__).parent / SCHEMA_VERSION)
    )
    args = ap.parse_args()
    out = pathlib.Path(args.outdir) / "hd_vectors.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(generate(), indent=2) + "\n")
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
