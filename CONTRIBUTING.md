# Contributing

Read [`README.md`](README.md) (Status) for the proof boundary, [`lean/README.md`](lean/README.md) for the module map and [`AGENTS.md`](AGENTS.md) for the agent workflow. The repository is MIT-licensed (see [`LICENSE`](LICENSE)).

## Before you start

- Search for overlapping work. Run `gh pr list -R Skanislav/pq-sap --state open --search "<topic or declaration>"` and the same command with `gh issue list`. Ask the author of an overlapping pull request before you start a competing one.
- Check the scope. ERC-8441 schemeId 3 with ML-KEM-1024 is the active target, and ML-KEM-768 is legacy evidence. Do not restore scheme-2 code, documents or paths. Their history is at `c8aa14f`.
- Put a new byte-level statement about ERC-8441 (an encoding, a decoder, scanner control flow) in the ERC's Lean package, and import it here. The byte layer here serves the security proofs. See [The ERC's Lean package](README.md#the-ercs-lean-package).
- Send changes to VCVio upstream. See [`lean/docs/maintenance/vcvio-upstream.md`](lean/docs/maintenance/vcvio-upstream.md) and [`.claude/skills/vcvio/references/contributing.md`](.claude/skills/vcvio/references/contributing.md).

## Build and check

From `lean/`:

```sh
lake exe cache get
lake build
python3 scripts/check_citations.py
python3 scripts/build_spec_page.py
```

From the repository root:

```sh
python3 lean/scripts/check_fixture_sync.py
python3 lean/scripts/check_writing.py --base origin/main   # advisory
```

The reference runner `python/erc8441_ref/run_vectors.py` replays the pinned vectors, as [`python/erc8441_ref/README.md`](python/erc8441_ref/README.md) describes.

In the devcontainer, run `pqbuild` from your Git worktree, and use `pqsync lake …` for other Lake commands (see [Build and check](README.md#build-and-check) in the README). If `pqsync` stops with "pqsync requires the devcontainer Lake cache configuration", export `LAKE_CACHE_DIR` to the devcontainer's Lake cache directory.

CI runs three jobs in [`.github/workflows/lean.yml`](.github/workflows/lean.yml). The first job runs `lake build`, rejects any `sorry` or warning under `lean/PqStealth/`, and runs the citation check. The second job builds the C library of the byte layer and runs the Rust tests under `rust/`, as [`rust/README.md`](rust/README.md) describes. The third job runs the reference vectors, the fixture sync check and the spec page build. The scripts need Python 3.11 or later, and CI uses 3.12.

## Lean sources

### File prologue

Follow the [file prologue](docs/contributing/docstrings.md#file-prologue). Do not add a copyright header to a file. The two files under `Crypto/` that carry a header keep it word for word.

### Docstrings

Follow the [docstring guide](docs/contributing/docstrings.md): the module docstring layout, the declaration docstrings and the rule that docstrings describe the tree as it is.

### Naming

- Follow Mathlib's `{head}_{op}_{rhs}` pattern. Theorems use `snake_case`, other terms use `lowerCamelCase`, and types and structures use `UpperCamelCase`.
- Security-notion names keep their acronym segments, as in VCVio: `ANO_CCA_Advantage` and `UKG_Game`.
- Profile prefixes are `mlkem1024_`, `mlkem768_`, `legacy768_`, `erc8441_` and `secp256k1_`.
- Suffixes are `_inhabited` and `_hypotheses_inhabited` for inhabitance witnesses, and `_sec2` for the corollary that discharges the SEC 2 facts. Replay rows are named `vNNN_…`.
- Do not use SCREAMING_CASE names.
- Do not rename an existing declaration for style alone.

### Tactics and options

- Write `simp only`, `simpa only`, `simp_all only` and `dsimp only` with explicit lemma lists. `norm_num`, `decide`, `omega`, `positivity` and `gcongr` are allowed.
- Never write `set_option linter.* false`. The one documented exception is `unicodeLinter`.
- Do not set `autoImplicit` in a file.
- Set `maxHeartbeats` only as `set_option maxHeartbeats N in` on one declaration.
- Do not merge a `sorry`. Park unfinished proofs with `stop`.
- Prefer `decide +kernel` to `native_decide`.

### Structure

- Respect the layering rule in the [module map](lean/README.md#module-map).
- Split a module that mixes independent arguments into a directory of parts, as in `KEM/KEMAnonymity/`, `Hybrid/HybridKEM/` and `MLKEM/SPRTwoHop/`.
- Put instance assumptions in a `variable` line only when the theorems in scope share them. Use `omit … in` for a one-off exception.
- Keep new and edited lines to 100 columns, except literals, URLs and `#guard_msgs` output. Do not reflow existing long lines on their own.

## Security statements

- Name the reduction: write `bound ≤ Adv (myReduction adv)`, never `∃ B, …` and never a hypothesis `∀ adv, Adv adv ≤ ε`.
- Give every hypothesis bundle an `_inhabited` witness and an `Axioms.lean` guard.
- Change an expected axiom list only for a dependency change that you understand.
- Name the residual terms in the statement and in the documents.
- Dispatch by the bound schemeId, never by payload length, and never fall back to ML-KEM-768.

## Evidence and tests

- A replay row or known-answer test checks one pinned vector value that no theorem implies. Its literals are pinned fixture values, which `check_fixture_sync.py` verifies (a slice of a value carries the `fixture-slice` marker).
- Prefer `decide +kernel`. A `native_decide` row has no axiom guard, so README "Evidence limits" lists it.
- An `example` that restates a lemma, or that proves `rfl` against a definition's own body, checks nothing.
- Replay and byte-layer results are not wire conformance.
- Run the reference runner when you change dispatch or vectors.

## Changing a declaration

When you rename, move or remove a public declaration, or change its statement, update these in the same commit:

1. The `Axioms.lean` guard.
2. The documentation citations: run `python3 scripts/check_citations.py --fix`, then the check.
3. The rows in `lean/docs/spec/map/`. `build_spec_page.py` fails on a missing declaration.
4. The names in both READMEs, in `lean/docs/` and in the module Main lists. Find them with `git grep -n '<old name>'`.
5. The docstrings that mention the declaration.

## Documentation

- Reference text and records follow the [writing guide](docs/contributing/writing.md#reference-text-and-records).
- [`README.md`](README.md) is the authoritative results summary. It has one entry per result: the notion, the model, the hypotheses, the budgets, the bound and the named reductions. Update the entry together with the theorem.
- Spec-map rows follow [`lean/docs/maintenance/spec-page.md`](lean/docs/maintenance/spec-page.md).
- Cite external sources through [`REFERENCES.md`](REFERENCES.md).
- The [writing guide](docs/contributing/writing.md), the [vocabulary](docs/contributing/vocabulary.md) and the checker are advice.

## Pull requests

### Title and commits

- Write an imperative subject that names the change, with no trailing period. Names keep their capitalization (ML-KEM-1024, SEC 2).
- Use no `type(scope):` prefix. Examples: "Reject a zero ephemeral scalar" and "Map ERC-8441 clauses to Lean declarations".
- A body is optional and uses plain prose.
- Add no AI-attribution or co-author line.

### Description

Fill [`.github/PULL_REQUEST_TEMPLATE.md`](.github/PULL_REQUEST_TEMPLATE.md). A passing build does not show that a statement matches its source, so compare each headline statement with its ERC clause or paper theorem.

### Size and stacking

- Send one topic per pull request.
- Put mechanical changes and mathematical changes in separate commits.
- Build each stacked pull request against its base, and name the base in the description.

### Tool-assisted contributions

You answer for the output of your tools.

- Read the headline statements and the description before you ask for review.
- Keep plans, handoff notes, and session and build logs out of commits. The `.tmp/` directory is git-ignored for them.
- Replace planning codes with findable references.
- Use one worktree per task, and do not open competing pull requests.

### Approval

Prepare changes locally and show them as a diff. Commit, push and open a pull request only after the maintainer gives an explicit OK.

## Licensing

Contributions are licensed under the MIT license in [`LICENSE`](LICENSE). Files do not carry per-file copyright headers, and a file that has one keeps it word for word.
