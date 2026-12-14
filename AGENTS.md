# Repository Guidelines

Guidance for AI coding assistants working in this repository. Every command and
path below is anchored in a manifest, script, or CI workflow. When in doubt,
trust the cited file over this document.

## Project Overview

Formal security proofs for **ERC-8441 schemeId 3**, a hybrid ML-KEM-768 +
secp256k1 stealth-address scheme on the deployed
[ERC-5564](https://eips.ethereum.org/EIPS/eip-5564) announcer. Start with
`README.md` (what is proved and what is not), then the design note for the area
you touch under `lean/docs/`.

The repository began as a different, scheme-2 design. That work is removed and
lives in git history. `docs/DECISIONS.md` is an append-only log that still
records it (entries up to D-040). Do not edit old entries, and do not restore
removed scheme-2 code or paths.

| Path | Role |
| --- | --- |
| `lean/PqStealth/` | Lean 4 / VCVio proofs. `lean/README.md` has the module map |
| `lean/docs/` | Design notes: `spr-two-hop.md`, `vcvio-pin.md`, `vcvio-upstream.md`, `tooling.md` |
| `docs/` | Decision log and `research/` notes |
| `.claude/skills/vcvio/` | VCVio usage notes and this repo's pin facts. Read it before Lean work |

## Development Commands

```sh
# lean/  (Lean and VCVio pinned in lean-toolchain, lakefile.toml, lake-manifest.json)
lake exe cache get        # Mathlib oleans only; VCVio compiles from source
lake build                # the build is the check; a cold build takes hours
python3 scripts/check_citations.py   # doc citations resolve to declarations
```

CI (`.github/workflows/lean.yml`) runs `lake build` and rejects any `sorry` or
warning under `lean/PqStealth/`.

## Lean Conventions

- Mathlib-style theorem names, `UpperCamelCase` structures.
- **`simp only [...]` with explicit lists, never bare `simp`**, so an upstream
  rename fails by name.
- Never `set_option linter.* false` (the one documented exception is
  `unicodeLinter`). Full cutover, no compatibility shims.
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
  `lean/docs/vcvio-pin.md`.
- Before proving anything against VCVio, read `.claude/skills/vcvio/SKILL.md`.
  The pinned source is at `lean/.lake/packages/VCVio/`; grep it for the API we
  actually build against.

## Pull Requests and Git

- **House rule: prepare changes locally, show the diff, and get an explicit OK
  before any commit, push, or PR, here or upstream.** That includes comments on
  upstream VCVio issues.
- Pull requests in this repository are stacked: each targets the branch below
  it. Keep a branch buildable on its own base.
- Commit messages are short and plain. Do not add AI attribution or co-author
  lines.
- Never commit secrets or `.env` files. Env names only in docs.
- Authorship: humans write project-facing specs. Do not generate or restore an
  ERC draft.
