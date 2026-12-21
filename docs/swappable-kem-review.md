# A swappable-KEM unlinkability argument for stealth addresses — review package

**Status: for external review.** This note describes a self-contained slice of
`lean/PqStealth/`: a KEM-generic stealth-address security layer, plus a proved
statement about *parallel* (PQ/T) hybrids, that together answer one question:
*if a stealth-address scheme depends on its KEM only through two named security
bounds, what does a hybrid KEM buy, and what can be swapped?*

Everything below is machine-checked at Lean `v4.36.0`, VCVio pinned at
`de1c84d6`. No `sorry`, no extra axioms: every theorem guarded in
`PqStealth/Axioms.lean` reports exactly `[propext, Classical.choice,
Quot.sound]`.

## 1. The claim

The receiving-side proof uses a KEM to derive a shared secret and publishes
its ciphertext. `KEM.unlinkAdvantage_le_of_anoCca` bounds passive announcement
unlinkability by **four terms**:

| Term | What the proof needs |
|---|---|
| Shared-secret hiding, each of the two branches | The IND-CPA advantage of its named reduction (`SharedSecretHiding`) |
| `auxKeyIndependence` | A separate scheme-level obligation: the tag and address must not identify the recipient even after replacement of the shared secret with a uniform value |
| Ciphertext anonymity | The ciphertext-only ANO-CPA advantage of the named reduction |

The theorem writes the anonymity term as ANO-CCA for the adversary that never
queries decapsulation; `KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO` proves
the exact equality. The stronger ERC assumptions are not required for this
passive game. The generic decomposition does not discharge any of the four
terms for a new scheme. See [`flexible-kem-schema.md`](flexible-kem-schema.md).

## 2. The hybrid result (the part worth reviewing)

For a **parallel** hybrid — X-Wing's shape, both ciphertexts published — the
following are proved for an arbitrary pair of KEMs, in the ciphertext-anonymity
(ANO-CPA) game, with no assumption beyond the free-rider hypothesis where
stated:

```
KEM.anonAdvantage_parallel_le_sum_uncond :
  anonAdvantage (parallel kem₁ kem₂ …) adv
    ≤ anonAdvantage kem₁ (redAdv₁ kem₂ adv) + anonAdvantage kem₂ (redAdv₂ kem₁ adv)

KEM.anonAdvantage_parallel_le_of_freeRider₁ :
  (free rider on leg 1)
    → anonAdvantage (parallel kem₁ kem₂ …) adv
        ≤ anonAdvantage kem₂ (redAdv₂ kem₁ adv)

KEM.anonAdvantage_eq_zero_of_freeRider :
  (free rider on kem) → anonAdvantage kem adv = 0     -- for every adv

KEM.anonAdvantage_parallel_eq₂ :
  anonAdvantage (parallel kem₁ kem₂ …) (projAdv₂ adv₂)
    = anonAdvantage kem₂ adv₂
```

`redAdv₁`/`redAdv₂` are **named, concrete** reduction adversaries — each
*samples both legs* and simulates the other, so the upper bounds hold for hybrid
adversaries that correlate their verdict across legs. The upper bounds use no
projection of the hybrid adversary onto one leg; `projAdv₂` in `_eq₂` goes the
other way, turning a leg-2 adversary into a hybrid adversary for the lower bound.

A parallel hybrid's ciphertext anonymity is bounded by the sum of its legs'
ciphertext-anonymity advantages against the explicit reduction adversaries.
Under the free-rider condition on leg 1, its term is zero. This is an
anonymity result only: no generic confidentiality-OR theorem follows.
`_eq₂` still gives a lower bound from leg 2. A recipient-independent
ciphertext leg contributes zero anonymity; the upper bound does not establish
an equality for arbitrary adversaries.

The concrete ML-KEM result below is likewise a bound on ciphertext anonymity,
not shared-secret confidentiality. Each of its two branches has three seeded
MLWE advantages and two separate idealization residuals
(`primitiveIdealization` and `keyIdealization`); those residuals are hypotheses,
not MLWE terms or established small constants. Active SPR is not bounded by
this passive proof.

### A concrete instance with explicit idealization terms

`HybridMLKEM.lean` composes the free-rider bound with the ML-KEM-768
SPR-to-MLWE reduction:

```
KEM.anonAdvantage_parallel_mlkem768_le_mlwe
```

For a leg 1 satisfying `CiphertextFreeRider` and ML-KEM-768 as leg 2, under any
`combine`, the hybrid's ANO-CPA advantage is at most the two per-branch
`mlkem768SprBound`s at the reduction adversary `redAdv₂ kem₁ adv`: three seeded
MLWE advantages plus the two named idealization terms (`primitiveIdealization`,
`keyIdealization`), per branch. This is the statement that does not pass through
a `∀ adv ≤ ε` assumption. It is ANO-CPA only, and the cost of `redAdv₂`
is documented, not proved (§3). `anonAdvantage_parallel_mlkem768_le_mlwe_inhabited`
discharges every hypothesis at a DH-shaped leg 1, so the conditional is not
vacuous through its hypotheses; it does not say the residual terms are small.

## 3. What is assumed, and the one honest gap

The four results above are per-adversary statements with no ε: the two
free-rider results assume `CiphertextFreeRider`, the upper bounds are against
the reduction adversaries `redAdv₁`/`redAdv₂` rather than the hybrid adversary
itself, and only leg 2 has a matching lower bound (`projAdv₂`). The *ε*
wrappers (`∀ adv, advantage adv ≤ ε`, which an earlier version had as
`anoCcaAssumed` and `indCcaAssumed`, now removed) carry a caveat the reviewer should see
stated plainly:

> A statement of the form `∀ adv, advantage adv ≤ ε` quantifies over **every**
> Lean function, and the `ProbComp` runtime has no cost model. An unbounded
> adversary can decide membership in a ciphertext image and win with advantage
> near 1, so no useful `ε` satisfies the predicate, and the ε-wrapped theorems
> are in practice vacuous.

Counting oracle queries alone does not bound internal computation. Cite
the per-adversary reductions rather than a blanket small bound. `HybridMLKEM`
is passive; the scoped active simulator equivalence in `CCAHybridReal` and the
conditional `UKG` reduction do not establish hybrid ANO-CCA.

## 4. Review asks

1. **The reduction adversaries.** `redAdv₁`/`redAdv₂` sample both legs and
   simulate the other. Is the simulation faithful enough that the sum bound is
   the tight statement one wants (vs. a leg-projection that would not cover
   correlating adversaries)? The branch history records two wrong attempts at
   the "correct" mixed encapsulation before the current form — worth a second
   pair of eyes on `b1_branch_true` / `hybridBranch_true_false_eq`.
2. **The free-rider predicate.** `CiphertextFreeRider` compares only the
   *ciphertext marginal* across recipients, not the `(C, K)` pair (which no real
   DH leg satisfies) and not with the measurable space as a parameter (which
   would be vacuously true). Confirm this is the right strength for Bao–Pan
   Lemma 4.
3. **Assumptions at use sites.** Are the two primitive idealizations and the
   scheme-level auxiliary-data obligation sufficiently explicit for a consumer?

## 5. How to check

```sh
cd lean && lake build          # v4.36.0, VCVio 17fee88a
# Axioms.lean audits the headline reductions and the active simulator equivalence
```

The modules in scope: `Advantage`, `Games`, `KEMAnonymity`, `HybridKEM`,
`KEMProfile` (plus the unchanged unlinkability game they build on). Nothing here
imports a spending-side or wire-format module; this is the receiving-side
security argument only.
