"""Pinned replay for ERC-8441 schemeId 3 with ML-KEM-1024.

Fixtures and source revisions are recorded in data/1024/ and data/HASHES.txt.
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

import scheme_1024 as S

HERE = Path(__file__).resolve().parent
DATA = HERE / "data" / "1024"

PROFILE = S.PROFILE_ID
PINNED = {
    "manifest.json": "680e9046673511c6834eb0fcf3f813bbfba3440c4e585cba85065a923dffcbd2",
    "section-1.json": "e05a67608ee48776b91b2e685342815c1f90fb3f77c70c78ecc3ba7cc158d151",
    "section-2.json": "8ab550da6749dc71b40414e078e6e4bf816acc275f6f320d40c45847cd1cf6bf",
    "keyGen.json": "8d146ce961a3a0cce325a449d8e9af34a60106f2297395f62c6babc8db6d516b",
    "encapDecap.json": "8afefb07e2171d0da76b5ff96d6b1dfc085ba0c8299f8c27839519d9ba643d9c",
    "encapDecap-tr1.json": "852152c46e695d52fb0cd7bca9c7802ccbc18339f01d0b3f06f0fdbd52ed7520",
}
SOURCE_PINS = {
    "keyGen.json": "1708c2d54d17a53577cd56694c002ef7a6687baaf05d567a077fee770a56d713",
    "encapDecap.json": "42d4cf0816c9998fd43259ffd28773944be096a94dff2140346fa3f6de75f055",
    "encapDecap-tr1.json": "d27b2713e9080430de259dc7dead23cdbec7debf392f09c0d032d444fe94c87f",
}

FROZEN_ROWS = (
    "V1-01", "V1-02", "V1-03", "V1-04", "V1-05", "V1-07",
    "V3-01", "V3-02", "V3-02a", "V3-03", "V3-04", "V3-05", "V3-06",
    "V3-06a", "V3-06b", "V3-07", "V3-08", "V3-08a", "V3-09", "V3-10",
    "V3-11", "V3-12", "V3-13", "V3-14", "V3-15", "V3-16", "V3-17",
    "V3-18", "V3-19", "V3-20",
)
ACVP_ROWS = {
    "keygen": ("keyGen.json", "keyGen", None),
    "encapsulation": ("encapDecap.json", "encapsulation", None),
    "decapsulation": ("encapDecap.json", "decapsulation", None),
    "encapsulation_key_check": ("encapDecap.json", "encapsulationKeyCheck", None),
}

H_ = "d8b37e9fb5fd784cc30b719589811092fce202abc0f500d6609a2f69f78b171f"
SS1 = bytes.fromhex("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
N1 = S.SECP_N
N1_HEX = format(N1, "064x")
N1M1_HEX = format(N1 - 1, "064x")

results: list[tuple[str, str, str]] = []
ACTIVE_ROWS: set[str] = set(FROZEN_ROWS)


def check(name: str, ok: bool, detail: str = "") -> None:
    if name in ACTIVE_ROWS:
        results.append((name, "PASS" if ok else "FAIL", detail))


def hexb(v) -> bytes:
    return bytes.fromhex(v) if isinstance(v, str) else v


def load(name: str):
    p = DATA / name
    b = p.read_bytes()
    if hashlib.sha256(b).hexdigest() != PINNED[name]:
        raise ValueError(f"hash mismatch for vendored {name} — refusing to run")
    return json.loads(b)


def _acvp_test(document: str, operation: str, tcid: int, *, key_format=None):
    """Select one frozen case from the explicitly matching parameter-set group."""
    raw = load(document)
    matches = []
    mode = raw.get("mode", "")
    expected_mode = "keyGen" if document == "keyGen.json" else "encapDecap"
    if document == "keyGen.json" and operation != "keyGen":
        raise ValueError(f"{document}: operation mismatch for {operation!r}")
    if mode != expected_mode:
        raise ValueError(f"{document}: unexpected mode {mode!r}")
    expected_revision = "FIPS203-tr1" if document.endswith("-tr1.json") else "FIPS203"
    if raw.get("revision") != expected_revision or raw.get("algorithm") != "ML-KEM":
        raise ValueError(f"{document}: ACVP document identity mismatch")
    expected_parameter = "ML-KEM-1024"
    for group in raw["testGroups"]:
        if group.get("parameterSet") != expected_parameter:
            continue
        if document != "keyGen.json" and group.get("function") != operation:
            continue
        if key_format is not None and group.get("keyFormat") != key_format:
            continue
        if document == "encapDecap-tr1.json" and key_format == "seed" and group.get("tgId") != 5:
            continue
        for test in group["tests"]:
            if test.get("tcId") == tcid:
                matches.append(test)
    if len(matches) != 1:
        raise ValueError(f"{document}: expected one {operation} tcId {tcid}, got {len(matches)}")
    required = {
        "keygen": {"d", "z", "ek", "dk"},
        "encapsulation": {"m", "ek", "k", "c"},
        "decapsulation": {"dk", "k", "c"},
        "encapsulationkeycheck": {"ek", "testPassed"},
    }[operation.lower()]
    if not required <= matches[0].keys():
        raise ValueError(f"{document}: tcId {tcid} lacks {operation} fields")
    return matches[0]


# ------------------------------------------------------------------ self-test

def selftest_secp() -> None:
    import coincurve

    for k in (
        1,
        2,
        N1 - 1,
        0x9110F8760A37D96052E3DCAF14862A147654F49F722CF213568CCEF1ECA2EC71,
    ):
        pub = coincurve.PublicKey.from_secret(k.to_bytes(32, "big")).format(
            compressed=False
        )
        x, y = S.scalar_mult(k)
        assert pub == b"\x04" + x.to_bytes(32, "big") + y.to_bytes(32, "big"), (
            f"scalar_mult {k:x}"
        )
    pk = coincurve.PublicKey.from_secret((7).to_bytes(32, "big"))
    pts = S.decompress_point(pk.format(compressed=True))
    assert pk.format(compressed=False)[1:] == b"".join(
        v.to_bytes(32, "big") for v in pts
    )
    ss = S.ecdh_x(0x11111, pk.format(compressed=True))
    x, y = S.scalar_mult(0x11111, S.decompress_point(pk.format(compressed=True)))
    want = coincurve.PrivateKey((0x11111).to_bytes(32, "big")).ecdh(
        pk.format(compressed=True)
    )
    # libsecp256k1 ecdh = SHA-256 over the 33-byte compressed shared point
    assert hashlib.sha256(S.compress_point(x, y)).digest() == want
    assert ss == x.to_bytes(32, "big")  # x-coordinate of the same shared point


# ------------------------------------------------------------- Section 1

def run_v1(d1: dict, d2: dict, selected: set[str] | None = None) -> None:
    selected = set(FROZEN_ROWS) if selected is None else selected
    if not (selected & {"V1-01", "V1-02", "V1-03", "V1-04", "V1-05", "V1-07"}):
        return
    h = S.sha256(S.DS_OFFSET + SS1) if selected & {"V1-01", "V1-02"} else b""
    if "V1-01" in selected:
        check(
            "V1-01",
            h == hexb(d1["V1-01"]["expect"]["base"])
            == hexb(d1["V1-01"]["expect"]["offset"]),
        )
    if "V1-02" in selected:
        if not h:
            h = S.sha256(S.DS_OFFSET + SS1)
        be = d1["V1-02"]["expect"]["offset_big_endian"]
        check("V1-02", be == format(int.from_bytes(h, "big"), "064x"))
    if "V1-03" in selected:
        check("V1-03", S.offset_from_base(bytes(32)) is None)
    if "V1-04" in selected:
        check("V1-04", S.offset_from_base(bytes.fromhex(N1_HEX)) is None)
    if "V1-05" in selected:
        check("V1-05", S.offset_from_base(bytes.fromhex(N1M1_HEX)) == N1 - 1)
    if "V1-07" in selected:
        vt = S.view_tag(SS1)
        e = d1["V1-07"]["expect"]
        check("V1-07", vt == hexb(e["view_tag"]) and len(vt) == e["view_tag_bytes"] == 1)


# ------------------------------------------------------------- Section 2 helpers

def acvp(sec: str, tcid: int) -> dict:
    try:
        document, operation, key_format = ACVP_ROWS[sec]
    except KeyError:
        raise KeyError(sec) from None
    return _acvp_test(document, operation, tcid, key_format=key_format)


def run_v3(d2: dict, selected: set[str] | None = None) -> None:
    selected = set(FROZEN_ROWS) if selected is None else selected
    for row in FROZEN_ROWS:
        if row in selected and row.startswith("V3-"):
            run_v3_row(row, d2)


def run_v3_row(row: str, d2: dict) -> None:
    v = d2[row]
    g, e = v["given"], v["expect"]
    ok = False
    detail = ""

    if row == "V3-01":
        seeds = g["seeds"]
        seed = hexb(seeds["128"])
        ok = (len(seed) == 128 and S.keygen(seed) is not None
              and all(_try_err(lambda s=s: S.keygen(s)) for s in
                      (seed[:95], hexb(seeds["96"]), hexb(seeds["127"]))))
    elif row == "V3-02":
        sp = hexb(g["spending_seed"])
        ok = all(_try_err(lambda delegated=delegated: S.keygen(sp + hexb(delegated)))
                 for delegated in g["delegated_objects_by_component"].values())
    elif row == "V3-02a":
        ok = S.keygen(hexb(g["spending_seed"]) + hexb(g["delegated"])) is not None
    elif row == "V3-03":
        ok = _try_err(lambda: S.decode_meta(hexb(g["meta_address"])))
    elif row == "V3-04":
        ss = S.ecdh_x(int.from_bytes(hexb(g["esk"]), "big"), hexb(g["viewing_pk_ec"]))
        ok = ss == hexb(e["ss_ec"]) and len(ss) == e["length"]
    elif row in {"V3-05", "V3-06", "V3-06a", "V3-06b", "V3-07", "V3-08"}:
        p = d2["V3-06"]["given"]["parts"]
        ds = d2["V3-05"]["given"]["domain_separator"].encode("ascii")
        parts = [hexb(p[k]) for k in ("ss_ec", "ss_pq", "epk", "ct", "viewing_pk_ec", "ek")]
        base = S.hybrid_combine(ds, *parts)
        if row == "V3-05":
            ikm = hexb(g["ikm"])
            ok = b"".join(parts) == ikm and S.sha3_256(ds + ikm) == base == hexb(e["ss"])
        elif row == "V3-06":
            ac = acvp("encapsulation", 51)
            pq, ct = S._KEM._encaps_internal(hexb(ac["ek"]), hexb(ac["m"]))
            ok = (g["acvp_encapsulation_tcId"] == 51 and pq == hexb(ac["k"]) == parts[1]
                  and ct == hexb(ac["c"]) == parts[3] and hexb(ac["ek"]) == parts[5]
                  and hexb(ac["m"]) == hexb(g["m"]) and base == hexb(e["ss"]))
        elif row == "V3-06a":
            ac51, ac52 = acvp("encapsulation", 51), acvp("encapsulation", 52)
            pq51, ct51 = S._KEM._encaps_internal(hexb(ac51["ek"]), hexb(ac51["m"]))
            pq52, ct52 = S._KEM._encaps_internal(hexb(ac52["ek"]), hexb(ac52["m"]))
            a = S.hybrid_combine(ds, *parts[:3], hexb(g["ct_a"]), *parts[4:])
            b = S.hybrid_combine(ds, *parts[:3], hexb(g["ct_b"]), *parts[4:])
            ok = (pq51 == hexb(ac51["k"]) == parts[1] and ct51 == hexb(ac51["c"]) == hexb(g["ct_a"])
                  and pq52 == hexb(ac52["k"]) and ct52 == hexb(ac52["c"]) == hexb(g["ct_b"])
                  and a == hexb(e["ss_a"]) and b == hexb(e["ss_b"]) and a != b)
        elif row == "V3-06b":
            b = S.hybrid_combine(ds, *parts[:4], hexb(g["viewing_pk_ec_b"]), parts[5])
            ok = base == hexb(e["ss_a"]) and b == hexb(e["ss_b"]) and b != base
        elif row == "V3-07":
            b = S.hybrid_combine(ds, *parts[:2], hexb(g["epk_parity_flipped"]), *parts[3:])
            ok = base == hexb(e["ss_a"]) and b == hexb(e["ss_b"]) and b != base
        else:
            epk, ct = hexb(g["epk"]), hexb(g["ct"])
            ok = (epk == parts[2] and ct == parts[3] and len(epk) == 33 and len(ct) == 1568
                  and epk + ct == hexb(e["ephemeralPubKey"])
                  and len(epk + ct) == e["ephemeralPubKey_bytes"] == 1601
                  and S.view_tag(base) == hexb(g["view_tag"]) == hexb(e["metadata"])
                  and e["payload_bytes"] == 1602)
    elif row == "V3-09":
        ac = acvp("keygen", 51)
        seed = hexb(g["keygen_seed"])
        out = S.keygen(seed)
        ok = (seed[64:] == hexb(ac["d"]) + hexb(ac["z"])
              and out.ek == hexb(ac["ek"]) and out.dk == hexb(ac["dk"])
              and out.meta_address == hexb(e["meta_address"])
              and len(out.meta_address) == e["meta_address_bytes"] == 1634
              and out.master_key == hexb(e["master"])
              and out.tracking_key == hexb(e["tracking"])
              and len(out.tracking_key) == e["tracking_bytes"] == 96
              and out.spending_pk == hexb(e["spending_pk"])
              and out.viewing_pk_ec == hexb(e["viewing_pk_ec"]))
    elif row == "V3-10":
        seeds = g["seeds"]
        ok = (all(_try_err(lambda key=key: S.keygen(hexb(seeds[key]))) for key in
                  ("spending_seed_0", "spending_seed_n", "viewing_ec_seed_0"))
              and S.keygen(hexb(seeds["spending_seed_n_minus_1"])) is not None)
    elif row == "V3-11":
        metas = g["meta_addresses"]
        good = hexb(metas["1634"])
        ok = (_try_err(lambda: S.decode_meta(hexb(metas["1633"])))
              and _try_err(lambda: S.decode_meta(hexb(metas["1635"])))
              and S.decode_meta(good) == (good[:33], good[33:66], good[66:]))
    elif row == "V3-12":
        ok = (_try_err(lambda: S.decode_meta(hexb(g["meta_address_nonpoint"])))
              and not _try_err(lambda: S.decode_meta(hexb(g["meta_address_valid"]))))
    elif row == "V3-13":
        addr = S.address_from_uncompressed(hexb(g["stealth_pk_uncompressed"]))
        ok = addr == hexb(e["address"]) and S.eip55(addr) == e["eip55"]
    elif row in {"V3-14", "V3-17"}:
        tcid = 97 if row == "V3-14" else 96
        ac = acvp("decapsulation", tcid)
        dk, ek = hexb(ac["dk"]), hexb(g["ek"])
        ann = {k: hexb(x) for k, x in g["announcement"].items()}
        ann["schemeId"] = S.SCHEME_ID
        keys = dict(viewing_ec=int.from_bytes(hexb(g["viewing_ec"]), "big"),
                    spending_pk=hexb(g["spending_pk"]), viewing_pk_ec=hexb(g["viewing_pk_ec"]),
                    ek=ek, dk=dk)
        layout = (g["acvp_decapsulation_tcId"] == tcid and len(dk) == 3168
                  and dk[1536:3104] == ek == hexb(ac["ek"])
                  and S.sha3_256(ek) == dk[3104:3136]
                  and len(dk[3136:]) == 32
                  and ann["ephemeralPubKey"][33:] == hexb(ac["c"]))
        if row == "V3-14":
            original = S._scan_expanded(ann, **keys)
            derived = S._scan_expanded(dict(ann, metadata=original.view_tag), **keys)
            ok = (layout and original.outcome == "skip" and original.stage == "tag"
                  and original.ss == hexb(e["ss"]) and original.ss_ec == hexb(e["ss_ec"])
                  and original.ss_pq == hexb(e["ss_pq"]) == hexb(ac["k"])
                  and original.view_tag == hexb(e["derived_view_tag"])
                  and derived.outcome == "match" and derived.address == ann["stealthAddress"])
        else:
            honest = S._scan_expanded(dict(ann, stealthAddress=hexb(g["stealthAddress_honest"])), **keys)
            lie = S._scan_expanded(dict(ann, stealthAddress=hexb(g["stealthAddress_lie"])), **keys)
            ok = (layout and honest.outcome == "match" and lie.outcome == "skip"
                  and lie.stage == "address" and honest.ss == hexb(e["ss"])
                  and honest.ss_ec == hexb(e["ss_ec"])
                  and honest.ss_pq == hexb(e["ss_pq"]) == hexb(ac["k"])
                  and honest.view_tag == hexb(e["view_tag"])
                  and honest.stealth_pk == hexb(e["stealth_pk"])
                  and honest.address == hexb(e["address"]))
    elif row in {"V3-08a", "V3-15", "V3-18"}:
        recipient = S.keygen(hexb(d2["V3-09"]["given"]["keygen_seed"]))
        bound = S.bind_scanner(recipient.tracking_key, recipient.meta_address)
        if row == "V3-08a":
            ann = {"schemeId": S.SCHEME_ID, "stealthAddress": bytes(20),
                   "ephemeralPubKey": hexb(g["ephemeralPubKey"])}
            a = bound.scan(dict(ann, metadata=hexb(g["metadata_view_tag_only"])))
            b = bound.scan(dict(ann, metadata=hexb(g["metadata_with_token_block"])))
            ok = (a.outcome == b.outcome == "skip" and a.stage == b.stage == "tag"
                  and a.view_tag == b.view_tag
                  and hexb(g["metadata_view_tag_only"])[0] == hexb(g["metadata_with_token_block"])[0])
        elif row == "V3-15":
            cases = [(hexb(g["ephemeralPubKeys"][str(n)]), b"\x02")
                     for n in g["ephemeralPubKey_lengths"]]
            cases += [(hexb(g["ephemeralPubKeys"]["1601"]), hexb(g["metadatas"][str(n)]))
                      for n in g["metadata_lengths"]]
            outcomes = [(epk, md, bound.scan({"schemeId": S.SCHEME_ID,
                                               "stealthAddress": bytes(20),
                                               "ephemeralPubKey": epk, "metadata": md}))
                        for epk, md in cases]
            ok = (sum(len(epk) != 1601 or not md for epk, md, _ in outcomes) == 4
                  and all((o.outcome == "skip" and o.stage == "entry")
                          if len(epk) != 1601 or not md else o.stage != "entry"
                          for epk, md, o in outcomes))
        else:
            def scan_epk(epk):
                return bound.scan({"schemeId": S.SCHEME_ID,
                                   "stealthAddress": bytes(20),
                                   "ephemeralPubKey": hexb(epk),
                                   "metadata": hexb(g["metadata"])})
            bad = [scan_epk(epk) for epk in g["ephemeralPubKeys"].values()]
            ok = (all(o.outcome == "skip" and o.stage == "entry" for o in bad)
                  and scan_epk(g["honest_ephemeralPubKey"]).stage != "entry")
    elif row == "V3-16":
        ss = hexb(g["ss"])
        sk, pk = S.recipient_key(int.from_bytes(hexb(g["spending_sk"]), "big"), ss)
        sk2, pk2 = S.recipient_key(int.from_bytes(hexb(g["spending_sk_near_n"]), "big"), ss)
        x, y = S.decompress_point(pk)
        ok = (format(S.H_ss_checked(ss), "064x") == e["H_ss"]
              and pk == hexb(e["stealth_pk"]) and format(sk, "064x") == e["stealth_sk"]
              and S.address_from_uncompressed(b"\x04" + x.to_bytes(32, "big") + y.to_bytes(32, "big")) == hexb(e["address"])
              and format(sk2, "064x") == e["near_n"]["stealth_sk"]
              and pk2 == hexb(e["near_n"]["stealth_pk"])
              and S.compress_point(*S.scalar_mult(sk)) == pk)
    elif row == "V3-19":
        bad = acvp("encapsulation_key_check", 156)
        good = acvp("encapsulation_key_check", 158)
        bm, gm = hexb(g["meta_address_invalid_ek"]), hexb(g["meta_address_valid_ek"])
        esk = int.from_bytes(bytes.fromhex("22" * 32), "big")
        ephemeral = S.Ephemeral(esk=esk, epk=S.compress_point(*S.scalar_mult(esk)), m=bytes(32))
        ok = (g["acvp_encapsulationKeyCheck_tcId_invalid"] == 156
              and g["acvp_encapsulationKeyCheck_tcId_valid"] == 158
              and bad["testPassed"] is False and good["testPassed"] is True
              and bm[66:] == hexb(bad["ek"]) and gm[66:] == hexb(good["ek"])
              and _try_err(lambda: S.sender_derive(ephemeral, bm)))
        if ok:
            try:
                ok = S.sender_derive(ephemeral, gm) is not None
            except ValueError:
                ok = False
    elif row == "V3-20":
        ok = True
        details = []
        for tcid in (85, 88, 90, 93, 98):
            case, expected = g[str(tcid)], e[str(tcid)]
            ac = _acvp_test("encapDecap-tr1.json", "decapsulation", tcid, key_format="seed")
            seed, annseed = hexb(case["keygen_seed"]), hexb(case["announce_seed"])
            recipient = S.keygen(seed)
            esk = int.from_bytes(annseed[:32], "big")
            ephemeral = S.Ephemeral(esk, S.compress_point(*S.scalar_mult(esk)), annseed[32:])
            derived = S.sender_derive(ephemeral, recipient.meta_address)
            ann = {"stealthAddress": derived["address"],
                   "ephemeralPubKey": derived["epk"] + derived["ct"], "metadata": derived["view_tag"]}
            wire_ann = dict(ann, schemeId=S.SCHEME_ID)
            bound = S.bind_scanner(recipient.tracking_key, recipient.meta_address)
            scanned = bound.scan(wire_ann)
            spend = S.compute_stealth_key(ann["stealthAddress"], ann["ephemeralPubKey"],
                                          recipient.tracking_key, int.from_bytes(recipient.master_key, "big"))
            lie = dict(wire_ann, stealthAddress=bytes([ann["stealthAddress"][0] ^ 1]) + ann["stealthAddress"][1:])
            checks = (seed[64:] == hexb(ac["d"]) + hexb(ac["z"]),
                      recipient.ek == hexb(ac["ek"]), recipient.dk == hexb(ac["dk"]),
                      S._KEM._decaps_internal(recipient.dk, hexb(ac["c"])) == hexb(ac["k"]),
                      recipient.meta_address == hexb(expected["meta_address"]),
                      recipient.master_key == hexb(expected["master"]),
                      recipient.tracking_key == hexb(expected["tracking"]),
                      ann == {k: hexb(x) for k, x in expected["announcement"].items()},
                      derived["ss_pq"] == hexb(expected["ss_pq"]),
                      derived["ss"] == hexb(expected["ss"]),
                      scanned.outcome == "match" and scanned.ss == hexb(expected["ss"]),
                      format(spend, "064x") == expected["stealth_sk"],
                      S.check_stealth_address(ann["stealthAddress"], ann["ephemeralPubKey"],
                                              recipient.tracking_key, recipient.spending_pk),
                      bound.scan(lie).outcome == "skip",
                      not S.check_stealth_address(lie["stealthAddress"], lie["ephemeralPubKey"],
                                                  recipient.tracking_key, recipient.spending_pk),
                      _try_err(lambda: S.compute_stealth_key(lie["stealthAddress"], lie["ephemeralPubKey"],
                                                             recipient.tracking_key,
                                                             int.from_bytes(recipient.master_key, "big"))))
            ok &= all(checks)
            details.append(f"{tcid}:{'ok' if all(checks) else 'failed'}")
        detail = ", ".join(details)
    check(row, bool(ok), detail)


def _try_err(f) -> bool:
    try:
        f()
        return False
    except ValueError:
        return True


# ------------------------------------------------------------------ main

def main() -> int:
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--scheme-id", type=int, default=S.SCHEME_ID)
    parser.add_argument("--profile", choices=(S.PROFILE_ID,))
    parser.add_argument("--row", action="append", dest="rows")
    args = parser.parse_args()
    if args.scheme_id != S.SCHEME_ID or (args.profile is not None and args.profile != S.PROFILE_ID):
        parser.error("unknown scheme ID or profile")
    global ACTIVE_ROWS
    if args.rows is not None:
        if len(set(args.rows)) != len(args.rows) or any(row not in FROZEN_ROWS for row in args.rows):
            parser.error("unknown or duplicate row")
        selected = args.rows
    else:
        selected = list(FROZEN_ROWS)
    ACTIVE_ROWS = set(selected)
    results.clear()
    # Validate fixture integrity and frozen row inventory before dispatch.
    try:
        manifest = load("manifest.json")
        expected_sources = {
            f"crates/kem/tests/acvp/{name}": SOURCE_PINS[name]
            for name in SOURCE_PINS
        }
        expected_files = {
            "section-1.json": {
                "sha256": PINNED["section-1.json"], "rows_in_plan": 7,
                "rows_present": 6, "rows_withdrawn_or_reserved": 1,
            },
            "section-2.json": {
                "sha256": PINNED["section-2.json"], "rows_in_plan": 24,
                "rows_present": 24,
            },
        }
        if manifest.get("tier1_source") != expected_sources or manifest.get("files") != expected_files:
            raise ValueError("fixture manifest inventory, counts, or digests mismatch")
        section1 = load("section-1.json")
        section2 = load("section-2.json")
        if section1.get("section") != "Section1" or section2.get("section") != "Section2":
            raise ValueError("fixture profile mismatch")
        d1, d2 = section1["vectors"], section2["vectors"]
        for name in ("keyGen.json", "encapDecap.json", "encapDecap-tr1.json"):
            document = load(name)
            mode = "keyGen" if name == "keyGen.json" else "encapDecap"
            revision = "FIPS203-tr1" if name.endswith("-tr1.json") else "FIPS203"
            if (document.get("algorithm") != "ML-KEM" or document.get("mode") != mode
                    or document.get("revision") != revision
                    or not any(g.get("parameterSet") == "ML-KEM-1024"
                               for g in document.get("testGroups", []))):
                raise ValueError(f"{name}: fixture profile mismatch")
    except (ValueError, OSError, json.JSONDecodeError) as exc:
        print(str(exc), file=sys.stderr)
        return 1
    if set(d1) != {row for row in FROZEN_ROWS if row.startswith("V1-")}:
        print("section-1 fixture inventory mismatch", file=sys.stderr)
        return 1
    if set(d2) != {row for row in FROZEN_ROWS if row.startswith("V3-")}:
        print("section-2 fixture inventory mismatch", file=sys.stderr)
        return 1
    if args.rows is None:
        selftest_secp()
        print("self-test: secp256k1 passed")
    # Dispatch only requested row checks. The section runners gate their row
    # bodies on this selection; shared fixture validation above is intentional.
    for row in selected:
        if row.startswith("V1-"):
            run_v1(d1, d2, {row})
        else:
            run_v3_row(row, d2)
    by_id = {name: (name, status, detail) for name, status, detail in results}
    ordered = [by_id[name] for name in selected if name in by_id]
    missing = [name for name in selected if name not in by_id]
    if missing:
        print(f"missing row results: {', '.join(missing)}", file=sys.stderr)
        return 1
    for name, status, detail in ordered:
        print(f"{status}  {name:<8} {detail}")
    passed = sum(status == "PASS" for _, status, _ in ordered)
    failed = len(ordered) - passed
    print(f"\n{passed}/{len(ordered)} checks passed, {failed} failed")
    return int(failed != 0)


if __name__ == "__main__":
    sys.exit(main())
