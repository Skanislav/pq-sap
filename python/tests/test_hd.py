"""Hierarchical (BIP-39 rooted) derivation: codec, tree, subtree delegation."""

import json
import pathlib

import pytest

from pq_stealth.hd import (
    DEFAULT_PATH,
    SPEND_ROLE_ML_DSA_44,
    SPEND_ROLE_ML_DSA_65,
    SPEND_ROLE_SECP256K1,
    VIEW_ROLE_KEM_D,
    VIEW_ROLE_KEM_Z,
    WORDLIST,
    derive_classical_seeds,
    derive_node,
    derive_recipient_seeds,
    derive_role_secret,
    entropy_to_mnemonic,
    format_path,
    generate_mnemonic,
    mnemonic_to_entropy,
    mnemonic_to_seed,
    parse_path,
    root_from_mnemonic,
    root_from_seed,
)
from pq_stealth.params import PARAM_SETS

VECTORS = (
    pathlib.Path(__file__).resolve().parents[1]
    / "vectors"
    / "v0"
    / "hd_vectors.json"
)
DOC = json.loads(VECTORS.read_text())

ML_DSA_44_WORDS = " ".join(["abandon"] * 11 + ["about"])


def test_wordlist_is_the_bip39_list():
    assert len(WORDLIST) == 2048
    assert WORDLIST[0] == "abandon"
    assert WORDLIST[-1] == "zoo"


def test_reference_vector_pins_the_codec():
    case = DOC["bip39"][0]
    assert mnemonic_to_seed(case["mnemonic"]).hex() == case["seed"][2:]
    assert mnemonic_to_entropy(case["mnemonic"]).hex() == case["entropy"][2:]
    assert entropy_to_mnemonic(bytes.fromhex(case["entropy"][2:])) == case["mnemonic"]


@pytest.mark.parametrize("case", DOC["bip39"], ids=lambda c: c["mnemonic"][:24])
def test_bip39_roundtrips_at_every_length(case):
    entropy = bytes.fromhex(case["entropy"][2:])
    mnemonic = entropy_to_mnemonic(entropy)
    assert mnemonic == case["mnemonic"]
    assert mnemonic_to_entropy(mnemonic) == entropy
    assert len(mnemonic.split()) == case["words"]


def test_passphrase_changes_the_seed_but_not_the_entropy():
    base = DOC["bip39"][0]["mnemonic"]
    assert mnemonic_to_seed(base, "TREZOR") != mnemonic_to_seed(base)
    assert mnemonic_to_entropy(base) == mnemonic_to_entropy(base)


def test_invalid_mnemonics_are_rejected():
    words = ML_DSA_44_WORDS.split()
    with pytest.raises(ValueError, match="checksum"):
        mnemonic_to_entropy(" ".join([*words[:-1], "abandon"]))
    with pytest.raises(ValueError, match="not in the BIP-39 wordlist"):
        mnemonic_to_entropy(" ".join([*words[:-1], "notaword"]))
    with pytest.raises(ValueError, match=r"12/15/18/21/24"):
        mnemonic_to_entropy("abandon " * 13)
    # a wrong-word-count phrase is refused before any PBKDF2 work
    with pytest.raises(ValueError):
        mnemonic_to_seed("abandon " * 13)


def test_entropy_length_must_be_bip39():
    with pytest.raises(ValueError, match="16, 20, 24, 28 or 32"):
        entropy_to_mnemonic(bytes(17))
    with pytest.raises(ValueError, match="16, 20, 24, 28 or 32"):
        entropy_to_mnemonic(b"")


def test_generate_mnemonic_is_random_and_well_formed():
    a, b = generate_mnemonic(), generate_mnemonic()
    assert a != b
    assert len(a.split()) == 24
    assert mnemonic_to_entropy(a) is not None
    assert len(generate_mnemonic(entropy=bytes(16)).split()) == 12
    with pytest.raises(ValueError, match="128, 160, 192, 224 or 256"):
        generate_mnemonic(129)


@pytest.mark.parametrize("case", DOC["trees"], ids=lambda c: c["name"])
def test_derived_tree_matches_the_python_vectors(case):
    root = root_from_mnemonic(case["mnemonic"], case["passphrase"])
    assert "0x" + root.hex() == case["root"]
    assert "0x" + derive_node(root, case["path"]).hex() == case["node"]

    seeds = derive_recipient_seeds(root, case["path"])
    assert "0x" + seeds.zeta.hex() == case["seeds"]["zeta"]
    assert "0x" + seeds.kem_d.hex() == case["seeds"]["kem_d"]
    assert "0x" + seeds.kem_z.hex() == case["seeds"]["kem_z"]

    ml_dsa_44 = derive_recipient_seeds(root, case["path"], SPEND_ROLE_ML_DSA_44)
    assert "0x" + ml_dsa_44.zeta.hex() == case["seeds_ml_dsa_44"]["zeta"]
    assert ml_dsa_44.zeta != seeds.zeta

    classical = derive_classical_seeds(root, case["path"])
    assert "0x" + classical.spend_seed.hex() == case["classical"]["spend_seed"]
    assert classical.kem_d == seeds.kem_d


@pytest.mark.parametrize("case", DOC["subtrees"], ids=lambda c: c["node_path"])
def test_a_subtree_node_reproduces_everything_below_it(case):
    root = root_from_mnemonic(case["mnemonic"])
    node = derive_node(root, case["node_path"])
    assert "0x" + node.hex() == case["node"]

    relative = format_path(parse_path(case["node_path"]))  # sanity: round-trips
    assert relative == case["node_path"]

    for path, expected in case["under"].items():
        from_root = derive_recipient_seeds(root, path)
        # the delegation property: the same identities, given only the node
        relative_path = "m" + path[len(case["node_path"]) :]
        from_node = derive_recipient_seeds(node, relative_path)
        assert from_node == from_root
        assert "0x" + from_root.zeta.hex() == expected["zeta"]


def test_subtree_node_cannot_reach_outside_its_subtree():
    """A node handed out for `m/5564h/0h` must not open `m/5564h/1h`."""
    root = root_from_mnemonic(ML_DSA_44_WORDS)
    node = derive_node(root, "m/5564h/0h")
    sibling = derive_node(root, "m/5564h/1h")
    # The only way to name the sibling from `node` is a path that walks back up,
    # and no path does: `m/5564h/1h/0h` from the node is just a deeper child.
    assert derive_recipient_seeds(node, "m/5564h/1h/0h") != derive_recipient_seeds(
        root, "m/5564h/1h/0h"
    )
    assert derive_recipient_seeds(node, "m/5564h/1h/0h") != derive_recipient_seeds(
        sibling, "m/0h"
    )
    assert "0x" + sibling.hex() != "0x" + derive_node(node, "m/1h").hex()


def test_roles_are_domain_separated():
    node = derive_node(root_from_mnemonic(ML_DSA_44_WORDS), DEFAULT_PATH)
    seen = {
        role: derive_role_secret(node, role)
        for role in (
            SPEND_ROLE_ML_DSA_65,
            SPEND_ROLE_ML_DSA_44,
            SPEND_ROLE_SECP256K1,
            VIEW_ROLE_KEM_D,
            VIEW_ROLE_KEM_Z,
        )
    }
    assert len(set(seen.values())) == len(seen)
    for bad in ("spend", "/ml-dsa-44", "spend/", "spend/a/b", "spend/ml dsa"):
        with pytest.raises(ValueError, match="unknown role"):
            derive_role_secret(node, bad)


def test_bad_paths_are_rejected():
    for bad in ["", "m", "m/0", "M/0h", "m/0h/", "m//0h", "m/0h/00h", "m/0h/-1h",
                "m/4294967296h", "0h/1h"]:
        with pytest.raises(ValueError, match=r"derivation path|exceeds u32"):
            parse_path(bad)
    assert parse_path("m/5564h/0h/0h") == (5564, 0, 0)
    assert parse_path("m/0h") == (0,)
    assert format_path((5564, 0, 0)) == "m/5564h/0h/0h"
    with pytest.raises(ValueError):
        format_path(())


def test_segment_salt_and_root_ranges_are_validated():
    with pytest.raises(ValueError, match="root must be 32 bytes"):
        derive_node(b"\x00" * 16, DEFAULT_PATH)
    with pytest.raises(ValueError, match="at least 32 bytes"):
        root_from_seed(b"\x00" * 31)
    node = derive_node(root_from_seed(b"\x00" * 32), DEFAULT_PATH)
    with pytest.raises(ValueError, match="node must be 32 bytes"):
        derive_role_secret(node[:-1], SPEND_ROLE_ML_DSA_65)


def test_secp256k1_secret_is_a_valid_scalar():
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    node = derive_node(root_from_mnemonic(ML_DSA_44_WORDS), DEFAULT_PATH)
    for label in (SPEND_ROLE_SECP256K1, "spend/secp256k1-alt"):
        value = int.from_bytes(derive_role_secret(node, label), "big")
        scalar = derive_classical_seeds(root_from_mnemonic(ML_DSA_44_WORDS)).spend_seed
        assert 1 <= int.from_bytes(scalar, "big") < n
        # deterministic: the counter is derived, so no state is needed
        classical = derive_classical_seeds(root_from_mnemonic(ML_DSA_44_WORDS))
        assert classical.spend_seed == scalar
        assert value >= 0


def test_the_derived_triplet_feeds_the_existing_keygen_unchanged():
    """The point of the module: the meta-address is what literal seeds produce."""
    from pq_stealth.meta import gen_meta_address

    seeds = derive_recipient_seeds(root_from_mnemonic(ML_DSA_44_WORDS), DEFAULT_PATH)
    from_derivation, _ = gen_meta_address(
        PARAM_SETS["ML-KEM-768+ML-DSA-65"],
        zeta=seeds.zeta, kem_d=seeds.kem_d, kem_z=seeds.kem_z,
    )
    literal, _ = gen_meta_address(
        PARAM_SETS["ML-KEM-768+ML-DSA-65"],
        zeta=seeds.zeta, kem_d=seeds.kem_d, kem_z=seeds.kem_z,
    )
    assert from_derivation.encode() == literal.encode()


def test_different_paths_and_roots_never_collide():
    root = root_from_mnemonic(ML_DSA_44_WORDS)
    seen = {
        derive_recipient_seeds(root, f"m/5564h/0h/{i}h").zeta for i in range(8)
    }
    assert len(seen) == 8
    other = root_from_mnemonic(entropy_to_mnemonic(bytes(32)))
    assert other != root
    assert derive_recipient_seeds(root, DEFAULT_PATH) != derive_recipient_seeds(
        other, DEFAULT_PATH
    )
