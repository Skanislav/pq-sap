# Maintaining the annotated ERC-8441 page

The [annotated ERC-8441](https://skanislav.github.io/pq-sap/erc8441.html) is built from plain
text files. Updating it needs Python 3.11 or newer and a text editor: no Lean build, no
third-party packages, and no generated files to commit. The map checks run in about a second and
name the row they reject.

## What lives where

| Path | Role |
| --- | --- |
| `lean/docs/spec/erc-8441.md` | The ERC text, pinned at the ethereum/ERCs commit named in `index.toml`. Never edit it by hand |
| `lean/docs/spec/map/index.toml` | The pin (`spec_commit`, `spec_date`, `spec_sha256`) and the page-level text (`about`, `security_intro`, `unmapped`) |
| `lean/docs/spec/map/NN-*.toml` | One file per section of the map; each `[[row]]` ties ERC text to Lean declarations |
| `lean/scripts/spec_map.py` | Validates the map |
| `lean/scripts/build_spec_page.py` | Validates, then writes the page |
| `lean/docs/spec/erc8441.html` | The page. Git-ignored: never commit it |
| `.github/workflows/lean.yml` | Builds the page on every run (artifact `erc8441-annotated`); publishes it from `main` after the Lean build passes |

## Build and look

From the repository root:

```sh
python3 lean/scripts/build_spec_page.py    # exit 1 and one line per problem, or "wrote …"
```

Open `lean/docs/spec/erc8441.html` in a browser.
`python3 lean/scripts/spec_map.py lean/docs/spec/map/NN-x.toml` validates single files, which is
handy while editing one section.

## A row

```toml
[[row]]
quotes = ["`ss_ec` MUST be the 32-byte x-coordinate alone."]
claim = "`ss_ec` is the 32-byte x-coordinate alone"
lean = "`Erc8441/Scheme3Secp256k1Concrete.lean secp256k1Packers1024`; `Erc8441/Scheme3Secp256k1Concrete.lean xCoordBytes`"
status = "definitional"
```

| Field | Meaning |
| --- | --- |
| `quotes` | One or more verbatim passages of `erc-8441.md` that the row is about. Required, also for `not covered` and `out of scope` rows: that is how the page shows a gap, or a passage that is not one |
| `within` | Optional. An ERC heading, written as in the file without the `#`s, that limits the quote search to that section. A file-level `within` applies to all of its rows |
| `claim` | What the Lean side states, in a sentence. Inline Markdown: `` `code` ``, `**bold**`, `[links](…)` |
| `lean` | Citations of the form `` `Path.lean name` `` (path relative to `lean/PqStealth/`), with any prose around them. Empty for `not covered` and `out of scope` |
| `status` | One of `proved`, `modelled`, `definitional`, `fixture`, `not covered`, `out of scope`, as defined in `index.toml` (`about`): the status of the strongest statement the row cites |
| `reason` | Required for an `out of scope` row and only there: `rationale`, `ecosystem policy`, `implementation` or `external assumption` |

Line numbers are never stored: the build finds each declaration by name and links to the line it
is on at that commit. Moving code needs no map change.

A row's id on the page is `NN.k`: the file number and the row's position in the file. Inserting
a row renumbers the rows after it, which changes their `#r-NN.k` links.

### Writing quotes

- Copy the text exactly, backticks, `**` and punctuation included. Line breaks and runs of spaces
  count as one space, so a quote may span the ERC's line breaks.
- Quote the shortest passage that carries the clause: a sentence, a list item's text, a table
  cell, a line of a code block. Use several quotes for a clause stated in several places.
- Start at the text, not at a list marker, a `#` or a table `|`. In a table, quote cells one by
  one.
- A quote must occur exactly once in its scope. When it does not, lengthen it or set `within`.
- Several rows may quote the same passage. The page colours a passage by the weakest status among
  its rows.
- A string that contains `"` can be written as a TOML literal string: `'…'`.

`grep -n 'text' lean/docs/spec/erc-8441.md` is the quickest way to find a passage and check
that it is unique.

## Common changes

**A new or stronger Lean result.** Add its citation to the row it bears on and raise the
`status` if the new statement justifies it, or add a row. A `not covered` row that gains a
citation must change status.

**A passage that no Lean statement should address.** Set `status = "out of scope"` with a
`reason`. Use it for motivation, comparisons with other specifications, ERC-6538 registry and
scheme-selection policy, implementation practice and figures from outside analyses. A clause
about the scheme's functions or games that Lean could state but does not is `not covered`, even
when writing the statement is hard.

**A Lean declaration renamed, moved to another file or deleted, or a file renamed.** The build
fails and names the row: `` `old` is declared 0 times in File.lean `` for a declaration,
`no file lean/PqStealth/…` for a file. Update the citation, or drop it and lower the status. Run
a `lake build` as usual for the Lean change itself.

**A cited declaration whose statement changed under the same name** (a new hypothesis, a weaker
bound, a narrower type). The build cannot see this: it resolves citations by name only, so the
row keeps its status. In the page's Lean tab, find the declaration and the rows citing it, and
re-check each row's claim and status against the new statement.

**A new revision of the ERC.**

1. Replace the pinned text and record the pin:

   ```sh
   C=<ethereum/ERCs commit>
   curl -fsSL "https://raw.githubusercontent.com/ethereum/ERCs/$C/ERCS/erc-8441.md" \
     -o lean/docs/spec/erc-8441.md
   sha256sum lean/docs/spec/erc-8441.md
   ```

   Set `spec_commit`, `spec_date` and `spec_sha256` in `map/index.toml`.
2. Build. Every row whose quote no longer matches, or now matches twice, is listed. Fix the
   quotes; when the clause itself changed, re-check the row's claim and status too.
3. Read `git diff lean/docs/spec/erc-8441.md`. A row whose quote still matches can still be
   wrong if the sentence around it changed meaning; the build cannot see that.
4. In the page, check the legend's "unquoted normative lines" count and the Gaps tab: a new line
   with MUST, SHOULD or MAY that no row quotes is underlined there. Quote it from an existing row
   or add a `not covered` or `out of scope` row.
5. If the revision changes test vectors, update `python/erc8441_ref/data/` and the Lean replays
   too; `lean/scripts/check_fixture_sync.py` checks that they agree.

**A new section file.** Name it `NN-short-title.toml` with an unused `NN`; files are shown in
name order. Top-level keys: `title`, `group` (the heading it is listed under), optional `within`,
`intro` and `note` (the section's stated limits, shown with each of its rows).

## When the build fails

| Message | Fix |
| --- | --- |
| `quote not found` | The text differs from the ERC, or lies outside the `within` section |
| `quote is ambiguous (ERC lines X and Y)` | Lengthen the quote or set `within` |
| `no heading '…' in the ERC text` | `within` must match a heading exactly, without the `#`s |
| `` `name` is declared 0 times in File.lean `` | Renamed, moved or deleted; cite the name as written on its declaration line |
| `no file lean/PqStealth/…` | The file was renamed or removed; fix the path in the citation |
| `` `name` is declared 2 times in File.lean `` | Two declarations in the file end in that name; cite the qualified name as written |
| `a row is 'not covered' or 'out of scope' exactly when lean cites nothing` | Add a citation, or set `not covered` or `out of scope`, whichever is true |
| `a row gives a reason exactly when it is 'out of scope'` | Add the `reason`, or remove it from a row with another status |
| `reason '…' is not one of …` | Use one of the four reasons listed under [A row](#a-row) |
| `erc-8441.md: sha256 differs` | The pinned text changed; if on purpose, update `spec_sha256` |
| `annotation markers changed the rendered ERC text` | A quote starts or ends inside Markdown syntax, such as a link target; move its boundary |
| `map link '…' does not resolve` | Relative links in `intro`, `note` and `index.toml` resolve from `lean/docs/spec/` |

## Before opening a pull request

- `python3 lean/scripts/build_spec_page.py` exits 0, and the changed passages look right in the
  browser.
- If you edited Markdown under `lean/docs/` or the READMEs: `python3 scripts/check_citations.py`
  from `lean/` (slow on a cold `.lake`).
- If you changed Lean: the usual `lake build`.

CI builds the page for the pull request; download it from the run's `erc8441-annotated` artifact
to review it.

## Publishing from a fork

1. In the fork, open the Actions tab and enable workflows: GitHub disables them on new forks.
2. Settings → Pages → Build and deployment → Source: **GitHub Actions**. This creates a
   `github-pages` environment that only the default branch can deploy from.
3. Push to `main`, or run the Lean workflow by hand on `main`. Once the Lean build and the page
   build pass, the page is at `https://<owner>.github.io/<repo>/erc8441.html`, with every Lean link
   pointing at the fork and the commit it was built from.

If the fork's default branch is not `main`, change the two `refs/heads/main` conditions in
`.github/workflows/lean.yml`.
