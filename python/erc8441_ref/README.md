# erc8441_ref — active schemeId-3 reference vectors

The active checkout model uses ML-KEM-1024 for schemeId 3, following ERC-8441 as updated in ethereum/ERCs `c5fab622` (2026-12-22). The earlier draft specified ML-KEM-768. The original 768 implementation and vector replay are retained as historical evidence in `scheme_768_legacy.py` and `run_vectors_768_legacy.py`; they are not dispatched by the active profile.

## Setup

The runners need `kyber-py`, `pycryptodome` and `coincurve` at the versions pinned in `requirements.txt`. From the repository root:

```sh
python3 -m venv /tmp/erc-venv
/tmp/erc-venv/bin/pip install -r python/erc8441_ref/requirements.txt
```

Any virtual environment works; `python/.venv/` is the gitignored local one.

## Active replay

From this directory run `/tmp/erc-venv/bin/python run_vectors.py` (or the interpreter of your venv). The runner selects schemeId 3 by default and supports explicit `--scheme-id 3`; unknown IDs are rejected before wire parsing. It prints one `PASS`/`FAIL` line per row and exits non-zero if any row fails. The 1024 fixtures and their `manifest.json` are pinned under `data/1024/`; `data/HASHES.txt` lists the file hashes.

## Lean fixture sync

The Lean replay modules copy hex literals from these fixtures. From the repository root, `python3 lean/scripts/check_fixture_sync.py` (standard library only) checks that every string literal in them is a hex byte string and that every hex literal and `0x…` numeral of at least 16 digits equals a value in the pinned JSON (the ML-KEM-1024 modules against `data/1024/` only; a slice of a fixture value must be marked `fixture-slice` in the Lean source). It exits 1 naming each one that does not. It does not check that a value belongs to the vector its theorem names, and it skips shorter literals. CI runs both the replay and this check (`reference-vectors` job in `.github/workflows/lean.yml`).

## Legacy replay

Run `/tmp/erc-venv/bin/python run_vectors_768_legacy.py` to replay the untouched 768 fixtures in `data/`. This historical runner does not define active schemeId-3 behavior.
