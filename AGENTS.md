# Repository Guidelines

Guidance for AI coding assistants working in this repository. Every command and
path below is anchored in a manifest, script, or CI workflow. When in doubt,
trust the cited file over this document.

[`CONTRIBUTING.md`](CONTRIBUTING.md) holds the contribution requirements and
[`docs/contributing/`](docs/contributing/) the writing, docstring and vocabulary
guides; this file does not repeat them.

## Fast start

1. Read the Status section of `README.md`, then `lean/README.md`.
2. Read `.claude/skills/vcvio/SKILL.md` before Lean work. The pinned checkout
   under `lean/.lake/packages/VCVio/` is the API authority.
3. Copy the style of these files:
   - `lean/PqStealth/Erc8441/OffsetDigest.lean`: a small, complete module.
   - `lean/PqStealth/Erc8441/AddressBlinding.lean`: `blindReduction`, a named reduction.
   - `lean/PqStealth/Erc8441/Scheme3Secp256k1Concrete.lean` with
     `lean/PqStealth/Erc8441/Erc8441Sec2Closed.lean`:
     `erc8441_scheme3_mlkem1024_hypotheses_inhabited` and its `_sec2` form.
   - `lean/PqStealth/Erc8441/Secp256k1CodecVectors.lean`: kernel-checked replay rows.
4. Use the commands under [Development Commands](#development-commands).

## Project Overview

The active development target is ML-KEM-1024: ERC-8441 as updated in ethereum/ERCs `c5fab622` (2026-12-22) moves schemeId 3 to ML-KEM-1024. This checkout does not claim wire conformance or deployed 1024 behavior. ML-KEM-768 is retained as legacy/reference evidence. Start with README.md and the relevant indexed notes under lean/docs/ or docs/.

The repository began as a different, scheme-2 design. That work and its decision
log are removed and live in git history (see `c8aa14f`). Do not restore removed
scheme-2 code, docs or paths.

| Path | Role |
| --- | --- |
| `lean/PqStealth/` | Lean 4 / VCVio proofs. `lean/README.md` has the module map |
| `lean/docs/` | Indexed proof explanations, active-security gaps, review handoff, and maintenance notes |
| `lean/ffi/`, `rust/` | The byte layer as a C library, its Rust bindings and the differential tests. A test oracle only; `rust/README.md` has the commands |
| `docs/` | Indexed design and research notes |
| `CONTRIBUTING.md` | Contribution requirements |
| `REFERENCES.md` | Papers and standards that the Lean sources and docs cite |
| `docs/contributing/` | Writing, docstring and vocabulary guides |
| `.github/PULL_REQUEST_TEMPLATE.md` | Pull request description template |
| `.claude/skills/vcvio/` | VCVio usage notes and this repo's pin facts. Read it before Lean work |

## Development Commands

```sh
# lean/  (Lean and VCVio pinned in lean-toolchain, lakefile.toml, lake-manifest.json)
lake exe cache get        # Mathlib oleans only; VCVio and EthLib compile from source
lake build                # the build is the check; a cold build takes hours
python3 scripts/check_citations.py   # doc citations resolve to declarations
python3 scripts/build_spec_page.py   # validates spec/map/ and writes the annotated ERC-8441 page
```

From the repository root:

```sh
python3 lean/scripts/check_fixture_sync.py
python3 lean/scripts/check_writing.py --base origin/main   # advisory
```

If you use the local devcontainer setup described in
[Build and check](README.md#build-and-check), run `pqbuild` from your Git
worktree or `pqsync lake …` for other Lake commands. Do not build directly
on the `/work` bind mount or bypass the shared cache lock. If `pqsync` stops
with "pqsync requires the devcontainer Lake cache configuration", export
`LAKE_CACHE_DIR` to the devcontainer's Lake cache directory. `pqsync` stages only
`lean/`; run `check_writing.py` and `check_fixture_sync.py` in the worktree.

CI (`.github/workflows/lean.yml`) runs `lake build` and rejects any `sorry` or
warning under `lean/PqStealth/`. A second job builds `libpqstealth_ffi.so` and
runs the Rust tests under `rust/`. A third job runs the reference vectors, the
fixture sync check and the spec page build.

## Repository-Specific Development Notes

### Proof and profile boundaries

- Keep claims aligned with proof status: generic δ-composition and conditional
  scheme completeness are proved, but the concrete ML-KEM failure bound remains
  a hypothesis. Existing anonymity reductions do not establish a concrete
  hybrid ANO-CCA guarantee.
- `lean/PqStealth/Axioms.lean` guards headline theorem dependencies, not the
  truth of assumptions. Preserve expected axiom lists unless dependencies
  genuinely change and the change is understood.
- Read `.claude/skills/vcvio/SKILL.md` and the relevant reference before Lean
  work. The checked-out VCVio at `lean/.lake/packages/VCVio/` is the API
  authority; upstream `main` may not match the pin.

### Tests, fixtures, and wire behavior

- Dispatch by the explicitly bound announcement schemeId before parsing:
  schemeId 3 selects ML-KEM-1024. Never infer a KEM from payload length, try
  parsers until one accepts, or fall back to ML-KEM-768. Reject unsupported IDs
  and profile/length mismatches.
- ML-KEM-768 references are legacy evidence only, not the active schemeId-3
  binding.
- Do not describe the formal byte combiner or vector replay as full ERC wire
  conformance; use the README's stated proof boundary.

### Change and verification workflow

- Before adding code or dependencies, check for a reference implementation or
  compatible pinned VCVio primitive. Reuse only an exact interface/semantic
  match; otherwise document the missing bridge and leave working local code
  intact.
- Run checks from `lean/`: `lake build` is the Lean/axiom/warning check, and
  `python3 scripts/check_citations.py` checks citations. For narrow Lean changes,
  build affected targets and callers; for doc-only changes, run the citation
  checker and inspect links to changed/deleted docs. CI runs both.
- Do not claim fixture behavior from source inspection alone; run the reference
  runner and profile-specific cases when changing dispatch or vectors. Confirm
  the runner command and fixture paths before relying on them.
- When you rename, move or restate a declaration, follow
  [`CONTRIBUTING.md`](CONTRIBUTING.md#changing-a-declaration).

## Lean Conventions

- Mathlib-style theorem names, `UpperCamelCase` structures. The naming summary
  is in [`CONTRIBUTING.md`](CONTRIBUTING.md#naming).
- **`simp only [...]` with explicit lists, never bare `simp`**, so an upstream
  rename fails by name. The same holds for `simpa only`, `simp_all only` and
  `dsimp only`. `norm_num`, `decide`, `omega`, `positivity` and `gcongr` are allowed.
- Never `set_option linter.* false` (the one documented exception is
  `unicodeLinter`). Full cutover, no compatibility shims.
- Set `maxHeartbeats` only as `set_option maxHeartbeats N in` on one declaration.
- Zero `sorry` and zero warnings in `lean/PqStealth/`. Park unfinished proofs
  with `stop` on a working branch, or in a scratch file; nothing incomplete
  merges.
- `lean/PqStealth/Axioms.lean` freezes `#print axioms` of the headline theorems
  with `#guard_msgs`. Never edit an expected list to make a build pass without
  understanding the change. A theorem that takes a hypothesis bundle needs an
  inhabitance witness, because `#print axioms` cannot see a vacuous statement.
- **Name the reduction.** Write `bound ≤ Adv (myReduction adv)`, never
  `∃ B, ...` or a hypothesis `∀ adv, Adv adv ≤ ε`. For a computational
  assumption the quantified form holds only at a trivial ε, even under query
  budgets.
- Do not run `lake update` casually. A pin bump is a reviewed act:
  `lean/docs/maintenance/vcvio-pin.md`.
- Before proving anything against VCVio, read `.claude/skills/vcvio/SKILL.md`.
  The pinned source is at `lean/.lake/packages/VCVio/`; grep it for the API we
  actually build against.
- Add no copyright header to a file, and use no `module`, `public section` or
  `@[expose]`: PqStealth is a package without the module system. A file starts
  as the [file prologue](docs/contributing/docstrings.md#file-prologue) says.
- Write module docstrings in the
  [documented layout](docs/contributing/docstrings.md#module-docstrings). Use
  `/-! ## Title -/` for sections and never an ASCII banner.
- Put instance assumptions in a `variable` line only when the theorems in scope
  share them, and use `omit … in` for a one-off exception.
- Keep new and edited lines to 100 columns. Prefer `decide +kernel` to
  `native_decide`.

## Writing

- Reference text is present tense; records may hold history. The
  [writing guide](docs/contributing/writing.md#reference-text-and-records) lists both.
- A claim carries its notion, model, hypotheses, budgets, bound and named
  reductions, and keeps the words "conditional", "legacy" and "not closed".
- "Legacy" means ML-KEM-768 evidence.
- Run `python3 lean/scripts/check_writing.py --base origin/main` as advice.

## Pull Requests and Git

- **House rule: prepare changes locally, show the diff, and get an explicit OK
  before any commit, push, or PR, here or upstream.** That includes comments on
  upstream VCVio issues.
- Pull requests in this repository are stacked: each targets the branch below
  it. Keep a branch buildable on its own base.
- Commit messages are short and plain. Do not add AI attribution or co-author
  lines. The subject rules are in
  [`CONTRIBUTING.md`](CONTRIBUTING.md#title-and-commits).
- Never commit secrets or `.env` files. Env names only in docs.
- Fill [`.github/PULL_REQUEST_TEMPLATE.md`](.github/PULL_REQUEST_TEMPLATE.md) for a PR.
- You answer for tool output: read the headline statements and the description
  before review ([`CONTRIBUTING.md`](CONTRIBUTING.md#tool-assisted-contributions)).
- Keep `.tmp/` scratch out of commits.
