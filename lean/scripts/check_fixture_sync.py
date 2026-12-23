#!/usr/bin/env python3
"""Check that the hex fixtures replayed in Lean are the pinned Python fixtures.

For each Lean vector-replay module, with comments removed:

* every string literal must be a hex byte string (hex digits only, even length);
  adjacent pieces joined by `++` are concatenated first;
* every hex string of at least 16 digits must EQUAL a string value of a pinned JSON
  fixture (case-insensitive, an optional `0x` prefix ignored). A byte-aligned slice of
  a fixture value is accepted only when the literal's line, or the line above it,
  carries the comment marker `fixture-slice`;
* every `0x…` numeral of at least 16 hex digits must equal, as a number, a hex string
  value of a pinned JSON fixture.

Shorter literals (tags, single bytes) are not checked: they occur by chance. The
ML-KEM-1024 modules are checked against `python/erc8441_ref/data/1024/` only; the
legacy replay module against every JSON under `python/erc8441_ref/data/`.

Usage: python3 lean/scripts/check_fixture_sync.py [lean files...]
With no arguments the replay modules in DEFAULT_FILES are checked. Exit 1 on any
miss, on a default module without a checked literal, or on missing fixtures; 0
otherwise. Standard library only.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent
ROOT = LEAN.parent
DATA = ROOT / "python" / "erc8441_ref" / "data"
# Module name -> fixture directory it is checked against.
SCOPES = {
    "Erc8441VectorReplay.lean": DATA,
    "MLKEM1024ReferenceChecks.lean": DATA / "1024",
    "Secp256k1CodecVectors.lean": DATA / "1024",
    "Erc8441WireVectors.lean": DATA / "1024",
}
DEFAULT_FILES = [LEAN / "PqStealth" / "Erc8441" / name for name in SCOPES]
MIN_DIGITS = 16
SLICE_MARKER = "fixture-slice"

STRING = re.compile(r'"((?:[^"\\]|\\.)*)"')
JOIN = re.compile(r"\s*\+\+\s*")
HEX = re.compile(r"[0-9a-fA-F]*")
NUMERAL = re.compile(r"\b0x([0-9a-fA-F]+)\b")


def strip_comments(text: str) -> str:
    """Lean source with `--` and (nested) `/- -/` comments blanked; newlines kept."""
    out: list[str] = []
    i, n, depth, in_string = 0, len(text), 0, False
    while i < n:
        ch, two = text[i], text[i:i + 2]
        if depth:
            if two == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif two == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 1
            elif ch == '"':
                in_string = False
            i += 1
        elif two == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif two == "--":
            end = text.find("\n", i)
            end = n if end == -1 else end
            out.append(" " * (end - i))
            i = end
        else:
            in_string = ch == '"'
            out.append(ch)
            i += 1
    return "".join(out)


def string_literals(code: str) -> list[tuple[int, list[str]]]:
    """String literals with line numbers; `"a" ++ "b"` is one entry with two pieces."""
    out: list[tuple[int, list[str]]] = []
    matches = list(STRING.finditer(code))
    i = 0
    while i < len(matches):
        j = i
        pieces = [matches[i].group(1)]
        while j + 1 < len(matches) and JOIN.fullmatch(code[matches[j].end():matches[j + 1].start()]):
            j += 1
            pieces.append(matches[j].group(1))
        out.append((code.count("\n", 0, matches[i].start()) + 1, pieces))
        i = j + 1
    return out


def fixture_values(scope: Path) -> set[str]:
    """Lower-case hex string values (no `0x`) of every JSON file under `scope`."""
    values: set[str] = set()

    def walk(node: object) -> None:
        if isinstance(node, dict):
            for child in node.values():
                walk(child)
        elif isinstance(node, list):
            for child in node:
                walk(child)
        elif isinstance(node, str):
            text = node.lower().removeprefix("0x")
            if text and HEX.fullmatch(text):
                values.add(text)

    for path in sorted(scope.rglob("*.json")):
        walk(json.loads(path.read_text()))
    return values


def is_byte_slice(value: str, values: set[str]) -> bool:
    return any(value in v and v.find(value) % 2 == 0 for v in values)


def shorten(value: str) -> str:
    return value if len(value) <= 80 else f"{value[:40]}…{value[-16:]} ({len(value)} digits)"


def check_file(path: Path, values: set[str], numbers: set[int]) -> tuple[int, int, list[str]]:
    raw = path.read_text()
    raw_lines = raw.splitlines()
    code = strip_comments(raw)
    shown = path.relative_to(ROOT) if path.is_relative_to(ROOT) else path
    checked = skipped = 0
    misses: list[str] = []
    for line, pieces in string_literals(code):
        value = "".join(pieces).lower()
        if not value:
            continue
        if not all(HEX.fullmatch(p) for p in pieces) or len(value) % 2:
            misses.append(f"{shown}:{line}: string is not a hex byte string: {shorten(value)}")
            continue
        if len(value) < MIN_DIGITS:
            skipped += 1
            continue
        checked += 1
        if value in values:
            continue
        marked = any(SLICE_MARKER in raw_lines[k] for k in (line - 2, line - 1) if 0 <= k < len(raw_lines))
        if marked and is_byte_slice(value, values):
            continue
        hint = " (a slice of a fixture value needs the `fixture-slice` marker)" \
            if is_byte_slice(value, values) else ""
        misses.append(f"{shown}:{line}: hex string is not a fixture value{hint}: {shorten(value)}")
    for match in NUMERAL.finditer(code):
        digits = match.group(1)
        if len(digits) < MIN_DIGITS:
            skipped += 1
            continue
        checked += 1
        if int(digits, 16) not in numbers:
            line = code.count("\n", 0, match.start()) + 1
            misses.append(f"{shown}:{line}: 0x numeral is not a fixture value: {shorten(digits)}")
    return checked, skipped, misses


def main(argv: list[str]) -> int:
    files = [Path(a).resolve() for a in argv] if argv else DEFAULT_FILES
    misses: list[str] = []
    checked = skipped = 0
    cache: dict[Path, tuple[set[str], set[int]]] = {}
    for path in files:
        if not path.is_file():
            misses.append(f"{path}: no such file")
            continue
        scope = SCOPES.get(path.name, DATA)
        if scope not in cache:
            values = fixture_values(scope)
            cache[scope] = (values, {int(v, 16) for v in values})
        values, numbers = cache[scope]
        if not values:
            misses.append(f"{path.name}: no JSON fixture values under {scope}")
            continue
        file_checked, file_skipped, file_misses = check_file(path, values, numbers)
        if not file_checked and not argv:
            file_misses.append(f"{path.name}: no fixture literal found")
        checked += file_checked
        skipped += file_skipped
        misses += file_misses
    for miss in misses:
        print(miss)
    print(f"{checked} literals checked, {skipped} short literals not checked, {len(misses)} problems")
    return 1 if misses else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
