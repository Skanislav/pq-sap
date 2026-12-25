# How this repo (lean/PqStealth) uses VCVio

Pointers into `lean/docs/` and `lean/PqStealth/`. The authoritative text lives there; this page
only says where to look and what is VCVio-specific.

## The pin
| | |
|---|---|
| `lean/lakefile.toml` | `require VCVio … rev = "0607939f61b5814eb6d2d74d7f22695e04ad5911"` |
| toolchain | `lean/lean-toolchain` (Lean 4.36.0) |
| manifest | frozen (`lean/lake-manifest.json`) |
| local VCVio checkout | `lean/.lake/packages/VCVio/`; grep there for the API we actually build against |

Bump procedure, cadence, sensitive files and axiom-guard behaviour: `lean/docs/maintenance/vcvio-pin.md`.
Never `lake update` casually: a bump drags Mathlib and the toolchain and rebuilds VCVio from
source (hours). Validate with `lake build` green and no warnings from `PqStealth/`. Worktrees
share one `lean/.lake` through a symlink; running `lake build` on a branch with a different
toolchain pin against that shared directory can disturb it, so build such a branch only after
its pin matches.

## What we carry because upstream lacks it
`lean/docs/maintenance/vcvio-upstream.md` lists the items and the proposed upstream changes. The ones that
touch code:
- `PqStealth/MLKEM/MLKEM.lean`: `DecidableEq` on the concrete ML-KEM encodings via
  `inferInstanceAs (DecidableEq ByteArray)` (upstream supplies them at the pin; the local copies
  are still carried), and `SampleableType` instances for `Rq`/`Tq` and `NeZero` for the modulus
  (also upstream at the pin, built differently).
- `PqStealth/MLKEM/SPRTwoHop/`: the seeded MLWE hop shapes `keyHopProblem`/`ctHopProblem`.
- `PqStealth/KEM/KEMAnonymity/`: `KEM.AnonExp` and `anonAdvantage`. The pin has KEM ANO-CPA and
  ANO-CCA games (`VCVio/CryptoFoundations/KeyEncapMech/ANO.lean`, VCVio #1187);
  `PqStealth/KEM/UpstreamANO.lean` bridges the local adversaries into them.

## Build-enforced guards
- `PqStealth/Axioms.lean`: `#guard_msgs (whitespace := lax) in #print axioms …` blocks; any
  `sorry` or new axiom in a headline theorem's cone is a compile error. Don't edit the expected
  lists to make a bump pass without understanding the upstream change. Keep commands one-line
  (mathlib `style.commandStart` linter interaction).

## Idioms that worked
- `by_equiv` → `rvcstep` / `rvcstep swap left|right` / `rvcgen` closes sample-reorder game
  equalities in a few lines (`SPRTwoHop.KEM.evalDist_anonSetup_bind_anonBranch`). After a
  `rvcstep swap right`, plain `rvcstep` can fail with "unexpected bound variable"; use
  `refine relTriple_bind (relTriple_refl _) ?_; intro a b hab; cases hab` instead.
- `Reorder.evalDist_pull₃…₆` pulls the k-th independent draw to the front, for permutations the
  `vcstep rw normalize` planner does not reach.
- `$[0..n]` is `Fin (n+1)`: index a list of length `l` with `$[0..l-1]`.
- `probFailure_of_liftM_PMF` makes every `Pr[⊥ | mx] = 0` hypothesis on a `ProbComp` vacuous.
- Two-phase adversaries carry a `State`.
- A `ProbComp` leg inside a larger oracle world: `[MonadLiftT ProbComp (OracleComp spec)]` works
  where `[unifSpec ⊂ₒ spec]` does not (there is no reflexive `SubSpec`). A handler for the
  second summand of `QueryImpl.add` needs an explicit `show QueryImpl … from` ascription.

## Proof-style policy in our tree
- `simp only [...]` with explicit lemma lists; no bare `simp`, so upstream renames fail by name.
- Deepest reach into VCVio's monadic API: `PqStealth/KEM/SharedSecretHiding.lean` (`evalDist`
  normal-form proofs). If upstream reworks `evalDist` or the bind normal form, start there.
- Hypothesis bundles need an inhabitance witness: `#print axioms` cannot see a vacuous theorem.
- Lean-language notes and the design essays are in `lean/docs/`; module reading order is
  `lean/README.md`.
