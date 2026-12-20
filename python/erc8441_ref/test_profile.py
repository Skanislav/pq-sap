"""Consumer-visible boundaries for the ML-KEM-1024 reference profile."""
import contextlib
import io
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import scheme as S
import run_vectors as V


class ProfileTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        vectors = V.load("section-2.json")["vectors"]
        cls.case = vectors["V3-20"]["given"]["85"]
        cls.expect = vectors["V3-20"]["expect"]["85"]
        cls.tracking = bytes.fromhex(cls.expect["tracking"])
        cls.meta = bytes.fromhex(cls.expect["meta_address"])
        cls.announcement = {k: bytes.fromhex(v) for k, v in cls.expect["announcement"].items()}
        cls.spending_sk = int(cls.case["keygen_seed"][:64], 16)

    def test_selected_rows_do_not_run_unrelated_keygen_and_keep_order(self):
        output = io.StringIO()
        with patch("sys.argv", ["run_vectors.py", "--row", "V3-13", "--row", "V1-03"]), \
             patch.object(S, "keygen", side_effect=AssertionError("unselected keygen")), \
             patch.object(V, "selftest_secp", side_effect=AssertionError("self-test")), \
             contextlib.redirect_stdout(output):
            self.assertEqual(V.main(), 0)
        lines = output.getvalue().splitlines()
        self.assertTrue(lines[0].startswith("PASS  V3-13"))
        self.assertTrue(lines[1].startswith("PASS  V1-03"))
        self.assertIn("2/2 checks passed, 0 failed", lines)

    def test_invalid_selection_rejected_before_fixture_access(self):
        for rows in (["V3-14b"], ["V3-13", "V3-13"]):
            argv = ["run_vectors.py"] + [part for row in rows for part in ("--row", row)]
            with self.subTest(rows=rows), patch("sys.argv", argv), \
                 patch.object(V, "load", side_effect=AssertionError("fixture accessed")), \
                 patch.object(V, "selftest_secp", side_effect=AssertionError("self-test")), \
                 contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as exc:
                V.main()
            self.assertEqual(exc.exception.code, 2)

    def test_manifest_required_and_integrity_checked_before_dispatch(self):
        with tempfile.TemporaryDirectory() as directory:
            manifest = Path(directory) / "manifest.json"
            with patch.object(V, "DATA", Path(directory)), \
                 patch("sys.argv", ["run_vectors.py", "--row", "V1-03"]), \
                 patch.object(V, "run_v1", side_effect=AssertionError("dispatched")), \
                 patch.object(V, "selftest_secp", side_effect=AssertionError("self-test")), \
                 contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(V.main(), 1)  # missing manifest
                manifest.write_bytes(b'{"tampered": true}')
                self.assertEqual(V.main(), 1)  # wrong digest
        load = V.load
        altered = load("manifest.json")
        altered["files"]["section-1.json"]["rows_present"] = 7
        with patch("sys.argv", ["run_vectors.py", "--row", "V1-03"]), \
             patch.object(V, "load", side_effect=lambda name: altered if name == "manifest.json"
                          else load(name)), \
             patch.object(V, "run_v1", side_effect=AssertionError("dispatched")), \
             contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(V.main(), 1)

    def test_malformed_address_skips_before_binding(self):
        missing = dict(self.announcement)
        del missing["stealthAddress"]
        cases = (missing, dict(self.announcement, stealthAddress="x" * 20),
                 dict(self.announcement, stealthAddress=bytes(19)),
                 dict(self.announcement, stealthAddress=bytes(21)))
        bound = S.bind_scanner(self.tracking, self.meta)
        for announcement in cases:
            with self.subTest(address=announcement.get("stealthAddress")), \
                 patch.object(S, "bind_scanner", side_effect=AssertionError("bound")):
                outcome = S.scan(b"", self.meta, announcement)
                self.assertEqual((outcome.outcome, outcome.stage), ("skip", "entry"))
                outcome = bound.scan(announcement)
                self.assertEqual((outcome.outcome, outcome.stage), ("skip", "entry"))

    def test_keygen_seed_boundaries(self):
        seed = bytes.fromhex(V.load("section-2.json")["vectors"]["V3-20"]
                             ["given"]["85"]["keygen_seed"])
        self.assertIsNotNone(S.keygen(seed))
        for size in (95, 96, 127):
            with self.subTest(size=size), self.assertRaises(S.KeygenError):
                S.keygen(seed[:size])

    def test_meta_and_ephemeral_widths_and_metadata_tail(self):
        self.assertEqual(len(self.meta), 1634)
        self.assertEqual(S.decode_meta(self.meta)[2], self.meta[66:])
        self.assertEqual(len(self.meta[66:]), 1568)
        self.assertEqual(len(self.announcement["ephemeralPubKey"]), 1601)
        with self.assertRaises((ValueError, S.KeygenError)):
            S.decode_meta(self.meta[:1250])
        good = S.scan(self.tracking, self.meta, self.announcement)
        self.assertEqual(good.outcome, "match")
        self.assertTrue(S.check_stealth_address(
            self.announcement["stealthAddress"], self.announcement["ephemeralPubKey"],
            self.tracking, self.meta[:33],
        ))
        self.assertEqual(
            S.compute_stealth_key(
                self.announcement["stealthAddress"], self.announcement["ephemeralPubKey"],
                self.tracking, self.spending_sk,
            ),
            int(self.expect["stealth_sk"], 16),
        )
        short = dict(self.announcement, ephemeralPubKey=self.announcement["ephemeralPubKey"][:1121])
        self.assertEqual(S.scan(self.tracking, self.meta, short).stage, "entry")
        self.assertEqual(S.scan(self.tracking, self.meta, short).outcome, "skip")
        tailed = dict(self.announcement, metadata=self.announcement["metadata"] + b"ignored")
        self.assertEqual(S.scan(self.tracking, self.meta, tailed).outcome, good.outcome)
        self.assertEqual(S.scan(self.tracking, self.meta, tailed).ss, good.ss)

    def test_malformed_wrong_scheme_and_wrong_address(self):
        wrong_scheme = dict(self.announcement, schemeId=4)
        self.assertEqual(S.scan(self.tracking, self.meta, wrong_scheme).stage, "entry")
        self.assertEqual(S.scan(self.tracking, self.meta, wrong_scheme).outcome, "skip")
        empty = dict(self.announcement, metadata=b"")
        self.assertEqual(S.scan(self.tracking, self.meta, empty).stage, "entry")
        wrong = dict(self.announcement, stealthAddress=bytes(20))
        self.assertEqual(S.scan(self.tracking, self.meta, wrong).outcome, "skip")
        self.assertFalse(S.check_stealth_address(
            wrong["stealthAddress"], wrong["ephemeralPubKey"],
            self.tracking, self.meta[:33],
        ))
        with self.assertRaises(ValueError):
            S.compute_stealth_key(
                wrong["stealthAddress"], wrong["ephemeralPubKey"],
                self.tracking, self.spending_sk,
            )
        malformed = dict(self.announcement)
        malformed.pop("metadata")
        self.assertEqual(S.scan(self.tracking, self.meta, malformed).stage, "entry")

    def test_bound_scanner_reuses_expansion_and_binds_tracking_key(self):
        expand = S._KEM._keygen_internal
        with patch.object(S._KEM, "_keygen_internal", wraps=expand) as wrapped:
            bound = S.bind_scanner(self.tracking, self.meta)
            first = bound.scan(self.announcement)
            second = bound.scan(self.announcement)
            self.assertEqual(first, second)
            self.assertEqual(first.outcome, "match")
            self.assertEqual(wrapped.call_count, 1)
        bad = bytearray(self.tracking)
        bad[0] ^= 1
        with self.assertRaises(S.KeygenError):
            S.bind_scanner(bytes(bad), self.meta)

    def test_binding_expands_changed_z_even_when_ek_is_unchanged(self):
        changed_tracking = bytearray(self.tracking)
        changed_tracking[64] ^= 1
        expand = S._KEM._keygen_internal
        with patch.object(S._KEM, "_keygen_internal", wraps=expand) as wrapped:
            original = S.bind_scanner(self.tracking, self.meta)
            changed = S.bind_scanner(bytes(changed_tracking), self.meta)
            self.assertEqual(wrapped.call_count, 2)
        self.assertNotEqual(original._dk, changed._dk)
        self.assertEqual(len(original._dk), 3168)
        self.assertEqual(len(changed._dk), 3168)
        self.assertEqual(original._dk[1536:3104], changed._dk[1536:3104])
        self.assertEqual(original._dk[-32:], self.tracking[-32:])
        self.assertEqual(changed._dk[-32:], bytes(changed_tracking[-32:]))
	


if __name__ == "__main__":
    unittest.main()
