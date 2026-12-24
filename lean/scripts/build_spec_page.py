#!/usr/bin/env python3
"""Render ERC-8441 with each mapped passage linked to its Lean declarations.

Reads the pinned ERC text (lean/docs/spec/erc-8441.md) and the clause map
(lean/docs/spec/map/*.toml, validated by spec_map.py) and writes one
self-contained page: the ERC text with every quoted passage highlighted by
status, a panel listing the map rows behind the clicked passage with the Lean
statements they cite, a row index, a declaration index, and a gap list. The
gap list also names every line of the ERC that uses an RFC 2119 keyword and
that no row quotes.

The page is a build output, not tracked: it embeds declaration line numbers,
which move with every Lean edit. CI builds it at the pushed commit, attaches it
to the run as an artifact, and publishes the build from `main` to GitHub Pages.

The renderer covers the Markdown the ERC and the map use (headings, fenced
code, pipe tables, flat lists, paragraphs, inline code, bold, links). It
renders the ERC twice, with and without the annotation markers, and fails if
the two differ once the markers are stripped, so annotation cannot alter the
spec text.

Usage: python3 lean/scripts/build_spec_page.py [--rev REV] [--repo OWNER/NAME] [--out PATH]
  --rev   git revision the Lean and doc links point at (default: main)
  --repo  GitHub repository the links point at (default: Skanislav/pq-sap)
  --out   output file (default: lean/docs/spec/erc8441.html, git-ignored)
Exit 1 on any map problem.
"""
from __future__ import annotations

import html
import json
import re
import sys
from bisect import bisect_right
from pathlib import Path

import spec_map
from spec_map import CITE, LEAN, SPEC_DIR, STATUSES, Decl

OUT = SPEC_DIR / "erc8441.html"
REPO = "Skanislav/pq-sap"
BASE = 0xF0000  # Supplementary Private Use Area-A: one marker per boundary
MARK = re.compile("[\U000f0000-\U000ffffd]")
RFC2119 = re.compile(r"\b(MUST|REQUIRED|SHALL|SHOULD|RECOMMENDED|MAY|OPTIONAL)\b")
BOILERPLATE = re.compile(r'"(?:NOT )?(?:MUST|REQUIRED|SHALL|SHOULD|RECOMMENDED|MAY|OPTIONAL)"')
LEAD = re.compile("^[\U000f0000-\U000ffffd]*")
ITEM = re.compile(r"^(\s*)([-*]|\d+\.) (.*)$")


def esc(s: str) -> str:
    return html.escape(s, quote=False)


def attr(s: str) -> str:
    return html.escape(s, quote=True)


def peel(line: str) -> tuple[str, str]:
    m = LEAD.match(line)
    return m.group(0), line[m.end():]


def split_cells(row: str) -> list[str]:
    body = row.strip()
    body = body[1:] if body.startswith("|") else body
    body = body[:-1] if body.endswith("|") else body
    cells, cur, tick = [], "", False
    for ch in body:
        if ch == "`":
            tick = not tick
        if ch == "|" and not tick:
            cells.append(cur.strip())
            cur = ""
        else:
            cur += ch
    cells.append(cur.strip())
    return cells


class Markdown:
    """A small CommonMark subset; `code` renders inline code, `link` resolves URLs."""

    def __init__(self, code=None, link=None):
        self.code = code or (lambda s: f"<code>{esc(s)}</code>")
        self.link = link or (lambda u: u)
        self.slugs: dict[str, int] = {}

    def inline(self, s: str) -> str:
        out, i = [], 0
        while i < len(s):
            c = s[i]
            if c == "`" and (j := s.find("`", i + 1)) > 0:
                out.append(self.code(s[i + 1:j]))
                i = j + 1
            elif s.startswith("**", i) and (j := s.find("**", i + 2)) > 0:
                out.append(f"<strong>{self.inline(s[i + 2:j])}</strong>")
                i = j + 2
            elif c == "[" and (m := re.compile(r"\[([^\]]*)\]\(([^)\s]+)\)").match(s, i)):
                out.append(f'<a href="{attr(self.link(m[2]))}">{self.inline(m[1])}</a>')
                i = m.end()
            else:
                out.append(esc(c))
                i += 1
        return "".join(out)

    def slug(self, text: str) -> str:
        base = re.sub(r"[^\w\- ]", "", MARK.sub("", text).lower()).strip().replace(" ", "-")
        n = self.slugs.get(base, 0)
        self.slugs[base] = n + 1
        return base if n == 0 else f"{base}-{n}"

    @staticmethod
    def starts_block(line: str) -> bool:
        s = peel(line)[1]
        return s.startswith(("```", "#", "|")) or bool(ITEM.match(s))

    def render(self, text: str) -> str:
        lines, out, i = text.split("\n"), [], 0
        while i < len(lines):
            mk, line = peel(lines[i])
            if not line.strip():
                if mk:  # a marker alone on a blank line belongs to the next block
                    lines[i + 1] = mk + lines[i + 1]
                i += 1
                continue
            if line.startswith("```"):
                lang, body, i = line[3:].strip(), [], i + 1
                while i < len(lines) and not peel(lines[i])[1].startswith("```"):
                    body.append(lines[i])
                    i += 1
                tail = peel(lines[i])[0] if i < len(lines) else ""
                cls = f' class="language-{attr(lang)}"' if lang else ""
                out.append(f"<pre><code{cls}>{esc(mk + chr(10).join(body) + tail)}</code></pre>")
                i += 1
            elif m := re.match(r"^(#{1,6}) (.*)$", line):
                n = len(m[1])
                out.append(f'<h{n} id="{attr(self.slug(m[2]))}">{self.inline(mk + m[2])}</h{n}>')
                i += 1
            elif line.startswith("|") and i + 1 < len(lines) and re.match(r"^\|[\s:|-]+\|?\s*$", peel(lines[i + 1])[1]):
                head = split_cells(line)
                rows, i = [], i + 2
                while i < len(lines) and peel(lines[i])[1].startswith("|"):
                    rmk, r = peel(lines[i])
                    cells = split_cells(r)
                    cells[0] = rmk + cells[0]
                    rows.append(cells)
                    i += 1
                head[0] = mk + head[0]
                th = "".join(f"<th>{self.inline(c)}</th>" for c in head)
                tb = "".join("<tr>" + "".join(f"<td>{self.inline(c)}</td>" for c in r) + "</tr>" for r in rows)
                out.append(f"<table><thead><tr>{th}</tr></thead><tbody>{tb}</tbody></table>")
            elif m := ITEM.match(line):
                ordered = m[2][0].isdigit()
                items: list[str] = []
                start = int(m[2][:-1]) if ordered else 1
                while i < len(lines):
                    imk, s = peel(lines[i])
                    im = ITEM.match(s)
                    if im and im[2][0].isdigit() == ordered:
                        items.append((mk if not items else imk) + im[3])
                        i += 1
                    elif s.strip() and items and not self.starts_block(lines[i]):
                        items[-1] += "\n" + imk + s.strip()
                        i += 1
                    elif not s.strip() and i + 1 < len(lines) and (nx := ITEM.match(peel(lines[i + 1])[1])) \
                            and nx[2][0].isdigit() == ordered:
                        i += 1
                    else:
                        break
                tag = "ol" if ordered else "ul"
                st = f' start="{start}"' if ordered and start != 1 else ""
                out.append(f"<{tag}{st}>" + "".join(f"<li>{self.inline(t)}</li>" for t in items) + f"</{tag}>")
            else:
                para = [mk + line]
                i += 1
                while i < len(lines) and peel(lines[i])[1].strip() and not self.starts_block(lines[i]):
                    para.append(lines[i])
                    i += 1
                out.append(f"<p>{self.inline(chr(10).join(para))}</p>")
        return "\n".join(out)


def front_matter(text: str) -> tuple[dict[str, str], str, int]:
    m = re.match(r"^---\n(.*?)\n---\n", text, re.S)
    meta = dict(line.split(": ", 1) for line in m[1].split("\n"))
    return meta, text[m.end():], m.end()


def erc_link(index: dict):
    def link(u: str) -> str:
        if m := re.fullmatch(r"\./eip-(\d+)\.md", u):
            return f"https://eips.ethereum.org/EIPS/eip-{m[1]}"
        if u.startswith("../"):
            return f"https://github.com/{index['spec_repo']}/blob/{index['spec_commit']}/{u[3:]}"
        return u
    return link


def statement(lines: list[str], line: int) -> str:
    """Docstring, attributes and signature of the declaration at 1-based `line`."""
    i = line - 1
    top = i
    while top > 0 and lines[top - 1].lstrip().startswith("@["):
        top -= 1
    if top > 0 and lines[top - 1].rstrip().endswith("-/"):
        j = top - 1
        while j > 0 and "/--" not in lines[j]:
            j -= 1
        top = j
    sig, k = [], i
    while k < len(lines) and k < i + 40:
        s = lines[k]
        if k > i and (not s.strip() or (not s.startswith((" ", "\t")) and not s.startswith(("|", "where")))):
            break
        if ":=" in s:
            sig.append(s[:s.index(":=")].rstrip())
            break
        sig.append(s)
        if s.rstrip().endswith(" where"):
            break
        k += 1
    return "\n".join(lines[top:i] + sig).rstrip()


def build(rev: str, repo: str) -> tuple[str, list[str]]:
    blob = f"https://github.com/{repo}/blob/{rev}"
    m = spec_map.load()
    problems = list(m.problems)
    index = m.index
    meta, body, body_at = front_matter(m.spec)

    rows = [r for s in m.sections for r in s.rows]
    row_sec = [k for k, s in enumerate(m.sections) for _ in s.rows]
    spans = [(a - body_at, b - body_at, k) for k, r in enumerate(rows) for a, b in r.spans]
    if any(a < 0 for a, _, _ in spans):
        problems.append("a quote falls in the ERC's front matter")

    # Normative lines no row quotes: RFC 2119 keywords outside fences and the boilerplate.
    gaps, offset, fenced = [], 0, False
    for line in body.split("\n"):
        if line.startswith("```"):
            fenced = not fenced
        elif not fenced and RFC2119.search(line) and not BOILERPLATE.search(line):
            lo = offset + len(re.match(r"^(\s*(?:[-*]|\d+\.)\s+|\|\s*)?", line).group(0))
            hi = offset + len(line.rstrip(" |"))
            if not any(a < hi and lo < b for a, b, _ in spans):
                gaps.append((lo, hi, len(rows) + len(gaps)))
        offset += len(line) + 1
    gap_info = [{"line": body[:lo].count("\n") + 1 + m.spec[:body_at].count("\n"),
                 "text": body[lo:hi]} for lo, hi, _ in gaps]
    marked = spans + gaps

    # Boundaries, one marker each, and the annotation set active after each.
    bounds = sorted({p for a, b, _ in marked for p in (a, b)})
    if len(bounds) > 0xFFFD:
        problems.append("too many annotation boundaries")
    groups: list[list[int]] = []
    group_of: dict[tuple[int, ...], int] = {}
    after: list[int] = []
    for j, p in enumerate(bounds):
        nxt = bounds[j + 1] if j + 1 < len(bounds) else p
        active = tuple(sorted({k for a, b, k in marked if a <= p < b and p < nxt}))
        if active and active not in group_of:
            group_of[active] = len(groups)
            groups.append(list(active))
        after.append(group_of.get(active, -1))
    pieces, last = [], 0
    for j, p in enumerate(bounds):
        pieces += [body[last:p], chr(BASE + j)]
        last = p
    pieces.append(body[last:])
    with_marks = "".join(pieces)

    link = erc_link(index)
    plain = Markdown(link=link).render(body)
    annotated = Markdown(link=link).render(with_marks)
    if MARK.sub("", annotated) != plain:
        problems.append("annotation markers changed the rendered ERC text")

    # Wrap each run of text between markers and tags in the group's span.
    out, cur = [], -1
    for tok in re.split(r"(<[^>]*>)", annotated):
        if tok.startswith("<"):
            out.append(tok)
            continue
        for part in re.split("([\U000f0000-\U000ffffd])", tok):
            if len(part) == 1 and MARK.match(part):
                cur = after[ord(part) - BASE]
            elif part:
                out.append(f'<span class="a" data-g="{cur}">{part}</span>' if cur >= 0 else part)
    spec_html = "".join(out)

    # Table of contents: headings with the rows and gaps whose first span lies under them.
    heads = [(mm.start(), len(mm[1]), mm[2]) for mm in re.finditer(r"^(#{2,4}) (.+)$", body, re.M)
             if body[:mm.start()].count("```") % 2 == 0]
    starts = [h[0] for h in heads]
    first: dict[int, int] = {}
    for a, _, k in marked:
        first[k] = min(first.get(k, a), a)
    slugger = Markdown()
    toc = [{"title": t, "level": lv, "id": slugger.slug(t), "rows": [], "gaps": 0} for _, lv, t in heads]
    for k, a in sorted(first.items()):
        h = bisect_right(starts, a) - 1
        if h >= 0:
            if k < len(rows):
                toc[h]["rows"].append(k)
            else:
                toc[h]["gaps"] += 1

    # Lean declarations and the rows citing them.
    decls = sorted(m.decls.values(), key=lambda d: (d.path, d.line))
    decl_ix = {(d.path, d.name): k for k, d in enumerate(decls)}
    files: dict[str, list[str]] = {}

    def lean_code(s: str) -> str:
        c = CITE.fullmatch(f"`{s}`")
        if c and (c["path"], c["name"]) in decl_ix:
            k = decl_ix[c["path"], c["name"]]
            return f'<button class="decl" data-d="{k}" title="{attr(c["path"])}">{esc(c["name"])}</button>'
        return f"<code>{esc(s)}</code>"

    def doc_link(u: str) -> str:
        if re.match(r"^[a-z]+:", u) or u.startswith("#"):
            return u
        target = (SPEC_DIR / u).resolve()
        if not target.exists():
            problems.append(f"map link {u!r} does not resolve")
        return f"{blob}/{target.relative_to(LEAN.parent).as_posix()}"

    md = Markdown(code=lean_code, link=doc_link)
    decl_data = []
    for d in decls:
        lines = files.setdefault(d.path, (spec_map.SRC / d.path).read_text().split("\n"))
        decl_data.append({"path": d.path, "name": d.name, "line": d.line,
                          "url": f"{blob}/lean/PqStealth/{d.path}#L{d.line}",
                          "text": statement(lines, d.line), "rows": []})
    row_data = []
    for k, r in enumerate(rows):
        ds = sorted({decl_ix[d.path, d.name] for d in r.decls})
        for x in ds:
            decl_data[x]["rows"].append(k)
        row_data.append({"id": r.id, "sec": row_sec[k], "status": r.status, "reason": r.reason,
                         "claim": md.inline(r.claim), "lean": md.inline(r.lean), "decls": ds})
    sec_data = [{"title": md.inline(s.title), "group": md.inline(s.group),
                 "intro": md.render(s.intro), "note": md.render(s.note)} for s in m.sections]

    data = {"statuses": list(STATUSES), "rows": row_data, "sections": sec_data, "decls": decl_data,
            "groups": groups, "gaps": gap_info, "toc": toc,
            "about": md.render(index.get("about", "")),
            "securityIntro": md.render(index.get("security_intro", "")),
            "unmapped": md.render(index.get("unmapped", ""))}
    spec_url = f"https://github.com/{index['spec_repo']}/blob/{index['spec_commit']}/{index['spec_path']}"
    pre = "".join(f"<tr><th>{esc(k)}</th><td>{Markdown().inline(v)}</td></tr>" for k, v in meta.items())
    page = TEMPLATE.substitute(
        title=esc(f"ERC-{meta['eip']}: {meta['title']}"),
        heading=esc(f"ERC-{meta['eip']}: {meta['title']}"),
        spec_url=attr(spec_url), commit=esc(index["spec_commit"]), date=esc(index["spec_date"]),
        rev=esc(rev), preamble=pre, spec=spec_html,
        data=json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/"),
    )
    return page, problems


from string import Template  # noqa: E402

TEMPLATE = Template(r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>$title, against the Lean development</title>
<!-- Generated by lean/scripts/build_spec_page.py from lean/docs/spec/erc-8441.md and lean/docs/spec/map/. Do not edit. -->
<style>
:root{--fg:#1f2328;--muted:#59636e;--bg:#fff;--panel:#f6f8fa;--border:#d1d9e0;--link:#0969da;
--proved:#1a7f37;--modelled:#9a6700;--definitional:#0969da;--fixture:#8250df;--not-covered:#cf222e;--out-of-scope:#8c959f;--gap:#cf222e}
@media (prefers-color-scheme:dark){:root{--fg:#e6edf3;--muted:#9198a1;--bg:#0d1117;--panel:#151b23;--border:#3d444d;--link:#4493f8;
--proved:#3fb950;--modelled:#d29922;--definitional:#4493f8;--fixture:#ab7df8;--not-covered:#f85149;--out-of-scope:#6e7681;--gap:#f85149}}
*{box-sizing:border-box}
body{margin:0;font:15px/1.55 -apple-system,BlinkMacSystemFont,"Segoe UI",Helvetica,Arial,sans-serif;color:var(--fg);background:var(--bg)}
a{color:var(--link)}
code,pre{font:13px/1.45 ui-monospace,SFMono-Regular,Menlo,Consolas,monospace}
code{background:var(--panel);padding:.1em .3em;border-radius:4px}
pre{background:var(--panel);padding:12px;border-radius:6px;overflow:auto}
pre code{background:none;padding:0}
table{border-collapse:collapse;margin:12px 0;display:block;overflow:auto}
th,td{border:1px solid var(--border);padding:4px 10px;text-align:left;vertical-align:top}
header{position:sticky;top:0;z-index:3;background:var(--bg);border-bottom:1px solid var(--border);padding:8px 16px;display:flex;flex-wrap:wrap;gap:6px 16px;align-items:center}
header h1{font-size:16px;margin:0}
header .pin{color:var(--muted);font-size:13px}
.legend{display:flex;flex-wrap:wrap;gap:6px}
.legend label{display:inline-flex;gap:4px;align-items:center;font-size:13px;border:1px solid var(--border);border-radius:12px;padding:1px 8px;cursor:pointer;user-select:none}
.dot{width:10px;height:10px;border-radius:50%;display:inline-block;background:var(--c)}
.layout{display:grid;grid-template-columns:240px minmax(0,1fr) 440px;gap:0}
nav,aside{position:sticky;top:var(--hh,56px);height:calc(100vh - var(--hh,56px));overflow:auto;padding:12px;font-size:13px}
nav{border-right:1px solid var(--border)}
aside{border-left:1px solid var(--border);background:var(--panel)}
nav a{display:flex;justify-content:space-between;gap:6px;text-decoration:none;color:var(--fg);padding:2px 4px;border-radius:4px}
nav a:hover{background:var(--panel)}
nav .l3{padding-left:14px}nav .l4{padding-left:24px}
nav .cov{display:inline-flex;gap:1px;width:var(--w);height:8px;border-radius:2px;overflow:hidden}
nav .cov i{display:block;height:8px;background:var(--c)}
nav b{font-weight:400;color:var(--gap)}
main{padding:8px 32px 50vh;min-width:0}
.preamble th{color:var(--muted);font-weight:500}
.notice{border:1px solid var(--border);border-left:4px solid var(--modelled);padding:8px 12px;border-radius:6px;font-size:14px;margin:12px 0}
.a{cursor:pointer;border-bottom:2px solid transparent;border-radius:2px}
.a.on{background:color-mix(in srgb,var(--c) 14%,transparent);border-bottom-color:var(--c)}
.a.gap{border-bottom:2px dashed var(--gap)}
.a.sel{outline:2px solid var(--c);background:color-mix(in srgb,var(--c) 30%,transparent)}
.a.gap.sel{--c:var(--gap)}
.s-proved{--c:var(--proved)}.s-modelled{--c:var(--modelled)}.s-definitional{--c:var(--definitional)}.s-fixture{--c:var(--fixture)}.s-not-covered{--c:var(--not-covered)}.s-out-of-scope{--c:var(--out-of-scope)}
.tabs{display:flex;flex-wrap:wrap;gap:4px;position:sticky;top:-12px;z-index:1;background:var(--panel);padding:8px 0;margin:-8px 0 8px}
.tabs button{border:1px solid var(--border);background:var(--bg);color:var(--fg);border-radius:6px;padding:3px 10px;cursor:pointer;font-size:13px}
.tabs button[aria-selected=true]{border-color:var(--link);color:var(--link)}
.card{background:var(--bg);border:1px solid var(--border);border-left:4px solid var(--c);border-radius:6px;padding:8px 10px;margin:8px 0}
.card .meta{display:flex;justify-content:space-between;gap:8px;color:var(--muted);font-size:12px}
.badge{display:inline-block;font-size:11px;border-radius:10px;padding:0 7px;color:#fff;background:var(--c);white-space:nowrap}
.card .claim{margin:4px 0}
.card .lean{font-size:13px}
button.decl{font:12px ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;border:1px solid var(--border);background:var(--panel);color:var(--link);border-radius:4px;padding:0 4px;cursor:pointer}
details{margin:4px 0}
details summary{cursor:pointer;font-size:12px}
details pre{margin:4px 0;font-size:12px;white-space:pre-wrap}
.note{font-size:13px;color:var(--muted)}
.rowlink{cursor:pointer;color:var(--link)}
.muted{color:var(--muted)}
h2,h3,h4{scroll-margin-top:calc(var(--hh,56px) + 8px)}
.flash{animation:flash 1.2s}
@keyframes flash{from{outline:3px solid var(--c)}to{outline:3px solid transparent}}
@media (max-width:1100px){.layout{grid-template-columns:minmax(0,1fr)}nav{display:none}aside{position:static;height:auto;border-left:0;border-top:1px solid var(--border)}}
</style>
</head>
<body>
<header>
<h1>$heading</h1>
<span class="pin">text of <a href="$spec_url">ethereum/ERCs <code>$commit</code></a> ($date) · Lean links point at <code>$rev</code></span>
<span class="legend" id="legend"></span>
</header>
<div class="layout">
<nav id="toc"></nav>
<main>
<div class="notice">Every highlighted passage is a quote that one or more rows of the clause map anchor to the ERC text. Its colour is the <em>weakest</em> status among those rows, in legend order from strongest to weakest, so a passage is green only when every row on it is proved; a row out of scope colours a passage only when no other row is on it. Untick a status in the legend to see the next one. Click a passage to see the rows, their status and the Lean statements they cite. A dashed underline marks a line with an RFC 2119 keyword that no row quotes. A status says how a clause relates to the Lean development; nothing here claims wire conformance. <a href="#" data-tab="about">How to read this page</a>.</div>
<table class="preamble">$preamble</table>
$spec
</main>
<aside>
<div class="tabs" role="tablist" id="tabs"></div>
<div id="panel"></div>
</aside>
</div>
<script type="application/json" id="data">$data</script>
<script>
"use strict";
const D=JSON.parse(document.getElementById("data").textContent);
const R=D.rows.length, OOS="out of scope", cls=s=>"s-"+s.replace(/ /g,"-");
const visible=new Set(D.statuses);
const spans=[...document.querySelectorAll(".a")];
const byGroup=new Map();
for(const el of spans){const g=+el.dataset.g;if(!byGroup.has(g))byGroup.set(g,[]);byGroup.get(g).push(el)}
const rowGroups=Array.from({length:R+D.gaps.length},()=>[]);
D.groups.forEach((ids,g)=>ids.forEach(k=>rowGroups[k].push(g)));
const H=s=>{const t=document.createElement("template");t.innerHTML=s;return t.content};
const e=(t,a={},...kids)=>{const n=document.createElement(t);for(const[k,v]of Object.entries(a)){if(k==="html")n.innerHTML=v;else if(k.startsWith("on"))n.addEventListener(k.slice(2),v);else n.setAttribute(k,v)}for(const c of kids)n.append(c);return n};
const count=s=>D.rows.filter(r=>r.status===s).length;
let selected=null, tab="sel";

function weakest(g){let b=null,o=null;for(const k of D.groups[g]){if(k>=R)continue;const s=D.rows[k].status;if(!visible.has(s))continue;if(s===OOS){o=s;continue}if(b===null||D.statuses.indexOf(s)>D.statuses.indexOf(b))b=s}return b??o}
function paint(){for(const[g,els]of byGroup){const s=weakest(g),gap=D.groups[g].some(k=>k>=R);for(const el of els){el.className="a"+(s?" on "+cls(s):"")+(gap?" gap":"")+(selected&&selected.groups.has(g)?" sel":"")}}}

function legend(){const L=document.getElementById("legend");for(const s of D.statuses){const cb=e("input",{type:"checkbox",checked:"",onchange:ev=>{ev.target.checked?visible.add(s):visible.delete(s);paint()}});L.append(e("label",{class:cls(s),title:"show or hide "+s},cb,e("span",{class:"dot"}),`$${s} $${count(s)}`))}L.append(e("label",{class:"",style:"--c:var(--gap)",title:"normative lines no row quotes"},e("span",{class:"dot",style:"background:var(--gap)"}),`unquoted normative lines $${D.gaps.length}`))}

function toc(){const N=document.getElementById("toc");for(const h of D.toc){const by={};for(const k of h.rows)by[D.rows[k].status]=(by[D.rows[k].status]||0)+1;const cov=e("span",{class:"cov",style:`--w:$${Math.min(64,4*h.rows.length)}px`,title:D.statuses.filter(s=>by[s]).map(s=>`$${by[s]} $${s}`).join(", ")});for(const s of D.statuses)if(by[s])cov.append(e("i",{class:cls(s),style:`flex:$${by[s]}`}));const right=e("span",{style:"display:inline-flex;gap:4px;align-items:center;flex:none"},cov);if(h.gaps)right.append(e("b",{title:"unquoted normative lines"},"·"+h.gaps));N.append(e("a",{href:"#"+h.id,class:"l"+h.level},e("span",{},h.title.replace(/`/g,"")),right))}}

function declBox(x,open){const d=D.decls[x];const det=e("details",{"data-d":x},e("summary",{},e("code",{},d.name)," ",e("a",{href:d.url,target:"_blank",rel:"noopener"},`$${d.path}:$${d.line}`)),e("pre",{},d.text));if(open)det.open=true;return det}
function card(k,withDecls){const r=D.rows[k],sec=D.sections[r.sec];
const c=e("div",{class:"card "+cls(r.status),id:"card-"+r.id},
 e("div",{class:"meta"},e("span",{html:sec.title}),e("span",{},e("a",{href:"#r-"+r.id,title:"link to this row"},r.id)," ",e("span",{class:"badge"},r.status))),
 e("div",{class:"claim",html:r.claim}),
 e("div",{class:"lean",html:r.status===OOS?'<span class="muted">out of scope: '+r.reason+'</span>':(r.lean||'<span class="muted">no Lean statement</span>')}));
if(withDecls){for(const x of r.decls)c.append(declBox(x,false));
 c.querySelectorAll("button.decl").forEach(b=>b.addEventListener("click",()=>{const d=c.querySelector(`details[data-d="$${b.dataset.d}"]`);d.open=!d.open}));
 if(sec.note)c.append(e("details",{},e("summary",{},"limits stated for this section"),e("div",{class:"note",html:sec.note})))}
else{c.addEventListener("click",ev=>{if(ev.target.closest("a,button"))return;goRow(k)});c.style.cursor="pointer"}
return c}

function gapCard(i){const g=D.gaps[i];return e("div",{class:"card",style:"--c:var(--gap)"},e("div",{class:"meta"},e("span",{},"ERC line "+g.line),e("span",{class:"badge"},"unquoted")),e("div",{class:"claim"},g.text),)}

function select(groupIds,focusRow){const ks=new Set();for(const g of groupIds)for(const k of D.groups[g])ks.add(k);
 const rowsSel=[...ks].filter(k=>k<R),gapsSel=[...ks].filter(k=>k>=R);
 const gs=new Set();for(const k of ks)for(const g of rowGroups[k])gs.add(g);
 selected={rows:rowsSel,gaps:gapsSel,groups:gs};paint();show("sel");
 if(focusRow!==undefined){const c=document.getElementById("card-"+D.rows[focusRow].id);if(c)c.scrollIntoView({block:"nearest"})}}

function goRow(k){const gs=rowGroups[k];if(!gs.length)return;select(gs,k);const els=byGroup.get(gs[0])||[];if(els[0]){els[0].scrollIntoView({block:"center"});els[0].classList.add("flash");setTimeout(()=>els[0].classList.remove("flash"),1300)}history.replaceState(null,"","#r-"+D.rows[k].id)}
function goGap(i){const k=R+i;select(rowGroups[k]);const els=byGroup.get(rowGroups[k][0])||[];if(els[0])els[0].scrollIntoView({block:"center"})}

const TABS=[["sel","Selection"],["rows","Rows"],["lean","Lean"],["gaps","Gaps"],["about","About"]];
function show(t){tab=t;for(const b of document.querySelectorAll("#tabs button"))b.setAttribute("aria-selected",b.dataset.t===t);document.querySelector("aside").scrollTop=0;const P=document.getElementById("panel");P.replaceChildren();
 if(t==="sel"){if(!selected){P.append(e("p",{class:"muted"},"Click a highlighted passage, or press j / k to step through them."));return}
  P.append(e("p",{class:"muted"},`$${selected.rows.length} row(s) anchored here`));
  const ord=[...selected.rows].sort((a,b)=>D.statuses.indexOf(D.rows[a].status)-D.statuses.indexOf(D.rows[b].status)||a-b);
  for(const k of ord)P.append(card(k,true));for(const k of selected.gaps)P.append(gapCard(k-R))}
 else if(t==="rows"){let last=-1;D.rows.forEach((r,k)=>{if(r.sec!==last){last=r.sec;const s=D.sections[r.sec];P.append(e("h4",{html:s.title}))}P.append(card(k,false))})}
 else if(t==="lean"){const q=e("input",{type:"search",placeholder:"filter declarations",style:"width:100%;margin-bottom:8px"});const box=e("div");P.append(q,box);
  const draw=()=>{box.replaceChildren();let last="";const f=q.value.toLowerCase();D.decls.forEach((d,x)=>{if(f&&!(d.name+" "+d.path).toLowerCase().includes(f))return;if(d.path!==last){last=d.path;box.append(e("h4",{},d.path))}const det=declBox(x,false);const ul=e("div",{class:"note"},"cited by ");d.rows.forEach((k,i)=>{if(i)ul.append(", ");ul.append(e("span",{class:"rowlink",onclick:()=>goRow(k)},D.rows[k].id))});det.append(ul);box.append(det)})};q.addEventListener("input",draw);draw()}
 else if(t==="gaps"){P.append(e("h4",{},"Rows with no Lean statement"),e("p",{class:"note"},"Rows marked out of scope are not gaps and are not listed here; tick only that status in the legend to see them."));D.rows.forEach((r,k)=>{if(r.status==="not covered")P.append(card(k,false))});
  P.append(e("h4",{},"Normative lines no row quotes"),e("p",{class:"note"},"Lines with an RFC 2119 keyword outside code blocks and outside the keyword boilerplate that no map row quotes. Some are covered in substance by a row quoting a neighbouring line."));
  D.gaps.forEach((g,i)=>{const c=gapCard(i);c.style.cursor="pointer";c.addEventListener("click",()=>goGap(i));P.append(c)});
  P.append(e("h4",{},"Summary from the map"),e("div",{class:"note",html:D.unmapped}))}
 else if(t==="about"){P.append(e("div",{html:D.about}),e("h4",{},"Security claims"),e("div",{html:D.securityIntro}))}}

function step(dir){const order=spans.filter(el=>el.classList.contains("on")||el.classList.contains("gap"));if(!order.length)return;
 let i=order.findIndex(el=>el.classList.contains("sel"));let j=i<0?0:i;
 const cur=i<0?null:+order[i].dataset.g;do{j=(j+dir+order.length)%order.length}while(cur!==null&&+order[j].dataset.g===cur&&j!==i);
 const el=order[j];select([+el.dataset.g]);el.scrollIntoView({block:"center"})}

legend();toc();
const T=document.getElementById("tabs");for(const[t,l]of TABS)T.append(e("button",{role:"tab","data-t":t,onclick:()=>show(t)},l));
document.querySelector("main").addEventListener("click",ev=>{const a=ev.target.closest("[data-tab]");if(a){ev.preventDefault();show(a.dataset.tab);return}const el=ev.target.closest(".a");if(el){select([+el.dataset.g]);const r=selected.rows[0];if(r!==undefined)history.replaceState(null,"","#r-"+D.rows[r].id)}});
document.addEventListener("keydown",ev=>{if(ev.target.closest("input,textarea"))return;if(ev.key==="j")step(1);else if(ev.key==="k")step(-1);else if(ev.key==="Escape"){selected=null;paint();show("sel")}});
const hh=()=>document.documentElement.style.setProperty("--hh",document.querySelector("header").offsetHeight+"px");addEventListener("resize",hh);hh();
paint();show("sel");
const m=location.hash.match(/^#r-(.+)$$/);if(m){const k=D.rows.findIndex(r=>r.id===decodeURIComponent(m[1]));if(k>=0)goRow(k)}
</script>
</body>
</html>
""")


def main(argv: list[str]) -> int:
    rev = argv[argv.index("--rev") + 1] if "--rev" in argv else "main"
    repo = argv[argv.index("--repo") + 1] if "--repo" in argv else REPO
    out = Path(argv[argv.index("--out") + 1]).resolve() if "--out" in argv else OUT
    page, problems = build(rev, repo)
    for p in problems:
        print(p)
    if problems:
        return 1
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(page)
    print(f"wrote {out} ({len(page) // 1024} KiB)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
