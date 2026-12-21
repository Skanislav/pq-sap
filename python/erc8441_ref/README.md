# erc8441_ref — active schemeId-3 reference vectors

The active checkout model uses ML-KEM-1024 for schemeId 3, following the confirmed upcoming scheme update. This is not a claim that the currently published EIP-8441 Draft has changed: it specifies ML-KEM-768. The original 768 implementation and vector replay are retained as historical evidence in `scheme_768_legacy.py` and `run_vectors_768_legacy.py`; they are not dispatched by the active profile.

## Active replay

From this directory run `../.venv/bin/python run_vectors.py`. The runner selects schemeId 3 by default and supports explicit `--scheme-id 3`; unknown IDs are rejected before wire parsing. The 1024 fixtures and manifest are pinned under `data/1024/` and `data/` respectively.

## Legacy replay

Run `../.venv/bin/python run_vectors_768_legacy.py` to replay the untouched 768 fixtures in `data/`. This historical runner does not define active schemeId-3 behavior.
