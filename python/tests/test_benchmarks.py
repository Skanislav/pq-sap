"""Regression tests for the two benchmark reporting bugs (#61, #62).

Both are pure-logic defects, so these exercise the extracted helpers directly
and need neither liboqs nor the elliptic-curve backend.
"""

import hashlib
import sys
from pathlib import Path

import pytest

# `python/benchmarks` is a script directory, not a package.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))

import scan_bench
import viewtag_sweep


# --------------------------------------------------------------- #62 scan_bench
def test_summarize_pairs_matches_with_the_fastest_run():
    """The fastest run is the non-final one and has its own match count."""
    runs = [(0.50, 7), (0.90, 0), (0.30, 3)]  # fastest is first, not last
    rec = scan_bench.summarize_runs(runs, n=1000)
    assert rec["best_s"] == 0.30
    assert rec["tag_matches"] == 3  # the fastest run's count, not the last (0)
    assert rec["per_announcement_us"] == pytest.approx(0.30 / 1000 * 1e6)


def test_summarize_is_not_the_old_min_time_last_matches_pairing():
    """Guard the exact failure: min(times) must not be paired with runs[-1]."""
    runs = [(0.10, 2), (0.20, 0)]
    rec = scan_bench.summarize_runs(runs, n=100)
    assert rec["tag_matches"] == 2
    assert rec["tag_matches"] != runs[-1][1]


def test_summarize_rejects_empty():
    with pytest.raises(ValueError):
        scan_bench.summarize_runs([], n=10)


# ------------------------------------------------------------- #61 viewtag_sweep
def test_tag_widths_reject_out_of_range():
    viewtag_sweep.validate_tag_widths([1, 2, 4, 32])  # ok
    with pytest.raises(ValueError):
        viewtag_sweep.validate_tag_widths([0])
    with pytest.raises(ValueError):
        viewtag_sweep.validate_tag_widths([33])


@pytest.mark.parametrize("width", [1, 2, 3, 4, 5])
def test_tag_ok_matches_at_every_supported_width(width):
    """A stored full digest compares correctly at 5 bytes, which the old
    4-byte storage ceiling made impossible to ever match."""
    ss = b"shared-secret"
    digest = hashlib.sha256(ss).digest()
    assert viewtag_sweep.tag_ok(digest, ss, width)
    # A different secret must not match at any width >= 1 in practice; check
    # the width-5 path is actually comparing 5 bytes by a one-byte mutation.
    other = bytearray(digest)
    other[4] ^= 0xFF  # flip the 5th stored byte only
    assert viewtag_sweep.tag_ok(bytes(other), ss, 4)  # first 4 still equal
    assert not viewtag_sweep.tag_ok(bytes(other), ss, 5)  # 5th now differs
