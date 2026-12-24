# A swappable-KEM unlinkability argument for stealth addresses — review package

**Status: for external review.** This note describes a self-contained slice of
`lean/PqStealth/`: a KEM-generic stealth-address security layer, plus a proved
statement about *parallel* hybrids, where both ciphertexts are public. The
verification baseline is the repository's pinned Lean and VCVio environment;
`PqStealth/Axioms.lean` guards the headline theorems.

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

For a **parallel hybrid** with both ciphertexts public, the following are
proved for an arbitrary pair of KEMs in the ciphertext-anonymity (ANO-CPA)
game. The free-rider hypothesis is required only where stated:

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
The upper bound is the sum of both legs' ciphertext-anonymity advantages
against the named reduction adversaries. Under the free-rider condition on
leg 1, its term is zero. The leg-2 projection is a separate lower-bound result
for embedded leg-2 adversaries, not an equality for arbitrary hybrid
adversaries. These results establish neither a generic confidentiality OR
nor a privacy hedge.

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
the per-adversary reductions rather than a blanket small bound. The scoped
active simulator equivalence in `CCAHybridReal` and the conditional `UKG`
reduction do not establish hybrid ANO-CCA by themselves.
`KEM.hybrid_ANO_CCA_Advantage_le` bounds it with a random-oracle combiner by named
ML-KEM-leg reductions, `γ` and `δ₂`, all open for ML-KEM-1024, and its witness takes
`γ = δ₂ = 1`, where the bound is trivial (see
[`cca-hybrid-statement.md`](../../lean/docs/active-security/cca-hybrid-statement.md)). The active target is ERC-8441
schemeId 3 → ML-KEM-1024, as updated in ethereum/ERCs `c5fab622` (2026-12-22);
this checkout does not claim wire conformance or deployed 1024 behavior. No concrete 1024 security/failure bound or KEM
reduction follows from parameter selection or vector replay. See the [Lean
overview](../../lean/README.md).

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
3. **Assumptions at use sites.** Can a consumer distinguish the KEM's
   reduction terms from the scheme-level auxiliary-data obligation?

## 5. How to check

```sh
cd lean && lake build          # v4.36.0, VCVio 17fee88a
# Axioms.lean audits the headline reductions and the active simulator equivalence
```

The modules in scope: `Advantage`, `Games`, `KEMAnonymity`, `HybridKEM`,
`KEMProfile` (plus the unchanged unlinkability game they build on). Nothing here
imports a spending-side or wire-format module; this is the receiving-side
security argument only.
