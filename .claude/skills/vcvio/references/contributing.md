# Contributing to VCVio (PRs, issues, file conventions)

Condensed from VCVio `CONTRIBUTING.md`, `AGENTS.md`, `.github/PULL_REQUEST_TEMPLATE.md` and `docs/agents/{writing,docstrings}.md` at main `85981025` (2026-12-23). Our pin `0607939f` may lag; its copies are under `lean/.lake/packages/VCVio/`. Apache 2.0.

## House rule first (this user)
Prepare everything locally (clone/branch/edit/build), **show the diff and the proposed PR text,
and wait for an explicit go-ahead** before any `git commit`, fork, push, `gh pr create` or issue
comment, upstream or in this repository. Never stack the commit onto the "build it" step.

## Before sending work
- `lake exe cache get && lake build` (Mathlib from cache; VCVio and the rest from source; a cold
  build is long).
- New `.lean` files: `./scripts/update-lib.sh` regenerates the umbrella import files.
- `lake exe axiomsweep --check` rejects `sorryAx` and non-standard axioms, `native_decide`
  included.
- `./scripts/validate.sh` runs the full local gate; `--lint`, `--test` and `--axioms` run one part.
- Python entry points run as `uv run --no-project --python 3.12 python scripts/…` (uv 0.13.6).
- Repo-wide options live in `lakefile.lean`; do not restate `autoImplicit = false` per file.
- **Never** silence linters (`set_option linter.* false`, `weak.linter.*`, lakefile lint-offs).
  Fix the declaration, proof, name or format. The only exception is `weak.linter.unicodeLinter`.
- Lean and Mathlib move together: `v4.36.0` on main.
- The file-length linter caps a file at 1500 lines.
- No `sorry` in finished work unless the PR explicitly preserves partial work (use `stop`).

## Check for overlap
`gh pr list -R Verified-zkEVM/VCVio --state open --search "<topic>"` and the same with
`gh issue list`. Ask the author of an overlapping PR before starting a competing one.

## File prologue and attribution
```lean
/-
Copyright (c) 2026 Author Name. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Author Name
-/

module
public import VCVio.…        -- transitive public surface
import Mathlib.…              -- implementation-only

/-!
# Title
-/
```
Header with the current year and the credited authors (or "VCVio Contributors"), blank line,
`module`, imports, blank line, module docstring. Attribution rules: new files get the current year
and credited authors; routine edits preserve the existing header; rewrite it only for a genuinely
new or replaced file; keep upstream credit on ported material; no separate AI-attribution line.

## Module scopes
- New files: plain `public section`, with `@[expose]` on each declaration whose unfolding is part
  of the API.
- Existing files keep `@[expose] public section`; `scripts/check-expose-boundary.sh` caps it.
- Runtime and executable modules use an opaque `public section`.
- `public import` is a transitive dependency, `public meta import` an exported compile-time
  dependency, `import` a private one, and `import all` gives a proof module a dependency's
  private implementation.
- Never `backward.privateInPublic` or `backward.proofsInPublic`.
- No cross-package `import all PolyFun.…`.
- PqStealth is a non-`module` package (`allowNonModules = true`): its files use plain `import`.
  Do not copy that style into an upstream PR.

## Docstrings and sections
- Every ordinary file has a module docstring in the Mathlib layout of PolyFun's docstring guide;
  public defs and major theorems have `/-- … -/`.
- Intrinsic and descriptive wording: cross-reference live siblings, never "renamed from",
  "replaces" or change history.
- Inline section breaks: `/-! ## Title -/`. **No ASCII banners.** A section big enough for a
  banner gets its own `namespace` or file.
- Cite papers publicly (title, venue, URL) through the upstream `REFERENCES.md`, not by repo-local
  path.

## Naming (Mathlib)
`{head_symbol}_{operation}_{rhs_form}`: `probOutput_bind_eq_tsum`, `support_pure`, `simulateQ_map`.
Props, types, structures and classes `UpperCamelCase` (`SecExp`, `SymmEncAlg`, `RelTriple`);
proofs `snake_case`; other terms `lowerCamelCase`; functions named like their return value.
Security-notion names carry acronym segments (`ANO_CCA_Advantage`); the `defsWithUnderscore`
linter rule governs underscores in definition names.

## Structure rules
- Respect the layering DAG (SKILL.md §5); `EvalDist/` never imports `OracleComp/`.
- No sub-directory umbrella modules; callers import the specific submodule.
- Full cutover on refactors: no deprecated aliases or compat wrappers.
- Delete obsolete commented-out code; preserve live partial proofs with `stop`.
- Prefer `preInsert`/`postInsert`-based wrappers over hand-rolled `QueryImpl`s; register
  automation-facing lemmas with `@[vcspec]`/`@[wpStep]`; gate new `@[grind norm]` rules against
  `VCVioTest/{ProbabilityTactics,MonadProbability,LongChainPrograms,GrindFailFast}.lean`.
- Section variables: gotcha 31.

## Security statements
- Name the reduction: `bound ≤ Adv (myReduction adv)`, never `∃ B, …` or a hypothesis
  `∀ adv, Adv adv ≤ ε`. A statistical ROM bound is the one exception.
- Hypothesis bundles in new theorems must be shown satisfiable (gotcha 14).

## Tests
A test earns its place by catching a plausible consumer-visible bug; a one-call tactic gate
(`VCVioTest/…`) guards each automation rule.

## Writing
Advice, not a gate: `scripts/check-writing.py --base origin/main` lists suggestions; leave clear,
correct text alone.

## PR title, description, size
- Title `<type>(<scope>): <subject>` with types `feat fix docs refactor perf test chore ci`. A
  breaking change adds `!` and a `docs/upgrades/pending/` entry.
- Fill the PR template: summary, verification, checklist. Headline results go in
  `docs/agents/headline-results.md`.
- One topic per PR; mechanical and mathematical changes in separate commits; stacked PRs each
  build against their base.
- Merge queue: maintainers merge; the async merge API handles stacked PRs.
- Tool-assisted work: you answer for the output; read the headline statements before review; keep
  plans, handoff notes and session logs out of commits; one worktree per task.

## Filing issues
Each issue: the failing snippet (minimal `#check`/`example` that errors at a named commit), why
it bites downstream, and the concrete proposed change. Group roadmap-level asks (e.g. KEM-level
IND-CPA, KEM anonymity, un-`sorry` ML-KEM security) into one discussion thread. Our queue:
`lean/docs/maintenance/vcvio-upstream.md` ("Suggested filing order").

## PR mechanics
- Branch from current `main` (not from our pin); `gh repo fork --remote` then push the branch;
  `gh pr create --repo Verified-zkEVM/VCVio`.
- Keep the diff to the change; don't touch headers of files you merely edit.
- Title in Conventional-Commit style as upstream uses (`feat(MLKEM): …`, `fix: …`, `refactor(…): …`).
- Stacked branches: restack with `git rebase --empty=drop --onto …`, review `git range-diff`.
