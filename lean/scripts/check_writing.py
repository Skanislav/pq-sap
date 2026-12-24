#!/usr/bin/env python3
"""Report optional wording suggestions for the prose in this repository.

Runs PolyFun's writing checker, from the PolyFun checkout at the revision that
`lean/lake-manifest.json` pins, with the settings in `lean/scripts/check-writing.toml` and the
vocabulary in `docs/contributing/vocabulary.md`. The suggestions are advice: read each one in
context and leave clear, correct text alone (`docs/contributing/writing.md`).

Run from the repository root:

    python3 lean/scripts/check_writing.py --base origin/main       # prose changed since the merge base
    python3 lean/scripts/check_writing.py FILE...                  # all prose in these files
    python3 lean/scripts/check_writing.py --stdin LABEL < text.md  # Markdown from standard input

The checkout is `lean/.lake/packages/PolyFun` (`lake build` or `lake env true` in `lean/` fetches
it); set POLYFUN_DIR to use another checkout at the pinned revision. Exit status 0 when the
checker ran, 2 on a usage, Git, pin or settings error. Python 3.11 or newer, standard library only.
"""
from __future__ import annotations

import os
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent
REPO = LEAN.parent
POLYFUN = Path(os.environ.get("POLYFUN_DIR") or LEAN / ".lake" / "packages" / "PolyFun")


def main() -> None:
    scripts = POLYFUN / "scripts"
    if not (scripts / "polyfun_scripts.py").is_file():
        print(f"check_writing.py: no PolyFun checkout at {POLYFUN}. Run `lake env true` in "
              "lean/, or set POLYFUN_DIR to a PolyFun checkout at the pinned revision.",
              file=sys.stderr)
        sys.exit(2)
    sys.dont_write_bytecode = True  # never write into a shared checkout
    sys.path.insert(0, str(scripts))
    import polyfun_scripts

    def run() -> int:
        checker = polyfun_scripts.writing_checker(LEAN)
        # The settings and the PolyFun pin live in the Lean package, but the prose spans the
        # whole repository: resolve Git and file paths from the repository root.
        checker.ROOT = REPO
        return checker.main(sys.argv)

    polyfun_scripts.run(run)


if __name__ == "__main__":
    main()
