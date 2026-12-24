#!/usr/bin/env python3
"""Load and validate the ERC-8441 clause map in lean/docs/spec/map/*.toml.

The map ties passages of the pinned ERC text (lean/docs/spec/erc-8441.md) to
Lean declarations. This script checks that

- the pinned ERC file has the sha256 recorded in map/index.toml;
- every `quotes` entry occurs exactly once in the ERC text (whitespace runs
  compare equal; `within` narrows the search to one heading's section);
- every citation `Path.lean name` (path relative to lean/PqStealth/) names a
  declaration of that file;
- a row is "not covered" or "out of scope" exactly when it cites nothing;
- a row gives a `reason`, one of REASONS, exactly when it is "out of scope".

Citations carry no line numbers: the line is looked up by name on every run,
so it cannot drift. build_spec_page.py renders the validated map.

Usage: python3 lean/scripts/spec_map.py [map-file.toml ...]
Exit 1 on any problem. Needs Python 3.11+ (tomllib).
"""
from __future__ import annotations

import hashlib
import re
import sys
import tomllib
from bisect import bisect_left
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

from check_citations import DECL

LEAN = Path(__file__).resolve().parent.parent
SRC = LEAN / "PqStealth"
SPEC_DIR = LEAN / "docs" / "spec"
SPEC = SPEC_DIR / "erc-8441.md"
MAP_DIR = SPEC_DIR / "map"
INDEX = MAP_DIR / "index.toml"

STATUSES = ("proved", "modelled", "definitional", "fixture", "not covered", "out of scope")
OUT_OF_SCOPE = "out of scope"
# Why a passage is not a statement Lean could check: see `about` in map/index.toml.
REASONS = ("rationale", "ecosystem policy", "implementation", "external assumption")
CITE = re.compile(r"`(?P<path>[\w./-]+\.lean) (?P<name>[A-Za-z_][\w.']*)`")
HEADING = re.compile(r"^(#{2,6}) (.+)$", re.M)
FENCE = re.compile(r"^```.*?^```$", re.M | re.S)


@dataclass(frozen=True)
class Decl:
    path: str   # relative to lean/PqStealth/
    name: str
    line: int   # 1-based line of the declaration keyword


@dataclass
class Row:
    id: str
    claim: str
    lean: str
    status: str
    reason: str    # one of REASONS for an "out of scope" row, else ""
    spans: list[tuple[int, int]]   # [start, end) offsets into the ERC text
    decls: list[Decl]


@dataclass
class Section:
    file: Path
    key: str
    title: str
    group: str
    intro: str
    note: str
    rows: list[Row] = field(default_factory=list)


@dataclass
class SpecMap:
    spec: str
    index: dict
    sections: list[Section]
    decls: dict[tuple[str, str], Decl]
    problems: list[str]


class Spec:
    """The ERC text with a whitespace-normalised view for quote lookup."""

    def __init__(self, text: str):
        self.text = text
        norm, pos, gap = [], [], True
        for i, ch in enumerate(text):
            if ch.isspace():
                if not gap:
                    norm.append(" ")
                    pos.append(i)
                    gap = True
            else:
                norm.append(ch)
                pos.append(i)
                gap = False
        self.norm, self.pos = "".join(norm), pos
        # Headings outside code fences: title -> [start, end) of the section.
        fenced = [m.span() for m in FENCE.finditer(text)]
        heads = [(m.start(), len(m[1]), m[2].strip()) for m in HEADING.finditer(text)
                 if not any(a <= m.start() < b for a, b in fenced)]
        self.scopes: dict[str, tuple[int, int]] = {}
        for k, (start, level, title) in enumerate(heads):
            end = next((s for s, lv, _ in heads[k + 1:] if lv <= level), len(text))
            self.scopes[title] = (start, end)

    def find(self, quote: str, within: str | None) -> tuple[int, int] | str:
        """[start, end) of the single occurrence of `quote`, or an error text."""
        q = " ".join(quote.split())
        if not q:
            return "empty quote"
        lo, hi = 0, len(self.norm)
        if within is not None:
            if within not in self.scopes:
                return f"no heading {within!r} in the ERC text"
            a, b = self.scopes[within]
            lo, hi = bisect_left(self.pos, a), bisect_left(self.pos, b)
        first = self.norm.find(q, lo, hi)
        if first < 0:
            return "quote not found" + (f" within {within!r}" if within else "")
        again = self.norm.find(q, first + 1, hi)
        if again >= 0:
            lines = [self.text.count("\n", 0, self.pos[i]) + 1 for i in (first, again)]
            return f"quote is ambiguous (ERC lines {lines[0]} and {lines[1]}); lengthen it or set `within`"
        return self.pos[first], self.pos[first + len(q) - 1] + 1


class Resolver:
    def __init__(self) -> None:
        self.files: dict[str, list[str] | None] = {}
        self.decls: dict[tuple[str, str], Decl] = {}

    def lines(self, path: str) -> list[str] | None:
        if path not in self.files:
            f = SRC / path
            self.files[path] = f.read_text().split("\n") if f.is_file() else None
        return self.files[path]

    def resolve(self, path: str, name: str) -> Decl | str:
        if (path, name) in self.decls:
            return self.decls[path, name]
        lines = self.lines(path)
        if lines is None:
            return f"no file lean/PqStealth/{path}"
        pat = re.compile(DECL.format(name=re.escape(name)) + r"(?![\w.'])")
        hits = [i for i, line in enumerate(lines, 1) if pat.match(line)]
        if not hits:
            # `def _root_.A.B.c` or `theorem B.c` cited by a shorter or longer dotted name.
            short = name.split(".")[-1]
            pat = re.compile(DECL.format(name=r"(?:[\w']+\.)*" + re.escape(short)) + r"(?![\w.'])")
            hits = [i for i, line in enumerate(lines, 1) if pat.match(line)]
        if len(hits) != 1:
            return f"`{name}` is declared {len(hits)} times in {path}"
        self.decls[path, name] = Decl(path, name, hits[0])
        return self.decls[path, name]

    def cited(self, md: str, where: str, problems: list[str]) -> list[Decl]:
        out = []
        for m in CITE.finditer(md):
            d = self.resolve(m["path"], m["name"])
            if isinstance(d, str):
                problems.append(f"{where}: {d}")
            else:
                out.append(d)
        return out


def load(files: list[Path] | None = None) -> SpecMap:
    problems: list[str] = []
    index = tomllib.loads(INDEX.read_text())
    raw = SPEC.read_bytes()
    if hashlib.sha256(raw).hexdigest() != index["spec_sha256"]:
        problems.append(f"{SPEC.name}: sha256 differs from spec_sha256 in {INDEX.name}")
    spec = Spec(raw.decode())
    res = Resolver()
    res.cited(index.get("about", ""), INDEX.name, problems)
    sections = []
    for f in files or sorted(p for p in MAP_DIR.glob("*.toml") if p != INDEX):
        data = tomllib.loads(f.read_text())
        key = f.stem.split("-")[0]
        sec = Section(f, key, data["title"], data.get("group", ""), data.get("intro", ""), data.get("note", ""))
        for part in ("intro", "note"):
            res.cited(getattr(sec, part), f"{f.name} {part}", problems)
        for k, r in enumerate(data.get("row", []), 1):
            where = f"{f.name} row {k} ({r.get('claim', '')[:40]!r})"
            status, lean = r.get("status"), r.get("lean", "")
            reason = r.get("reason", "")
            if status not in STATUSES:
                problems.append(f"{where}: status {status!r} is not one of {STATUSES}")
            decls = res.cited(lean, where, problems)
            if (status in ("not covered", OUT_OF_SCOPE)) != (not CITE.search(lean)):
                problems.append(f"{where}: a row is 'not covered' or 'out of scope' exactly when "
                                "`lean` cites nothing")
            if (status == OUT_OF_SCOPE) != bool(reason):
                problems.append(f"{where}: a row gives a `reason` exactly when it is 'out of scope'")
            elif reason and reason not in REASONS:
                problems.append(f"{where}: reason {reason!r} is not one of {REASONS}")
            spans = []
            quotes = r.get("quotes", [])
            if not quotes:
                problems.append(f"{where}: no quotes")
            for q in quotes:
                hit = spec.find(q, r.get("within", data.get("within")))
                if isinstance(hit, str):
                    problems.append(f"{where}: {hit}: {' '.join(q.split())[:70]!r}")
                else:
                    spans.append(hit)
            sec.rows.append(Row(f"{key}.{k}", r.get("claim", ""), lean, status, reason, spans, decls))
        sections.append(sec)
    return SpecMap(spec.text, index, sections, res.decls, problems)


def main(argv: list[str]) -> int:
    m = load([Path(a).resolve() for a in argv] or None)
    for p in m.problems:
        print(p)
    rows = [r for s in m.sections for r in s.rows]
    by = Counter(r.status for r in rows)
    print(f"{len(m.sections)} sections, {len(rows)} rows ("
          + ", ".join(f"{by[s]} {s}" for s in STATUSES) + f"), {len(m.decls)} declarations, "
          f"{len(m.problems)} problem(s)")
    return 1 if m.problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
