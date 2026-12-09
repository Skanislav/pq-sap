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

A stealth-address receiver uses its KEM for exactly two cryptographic purposes:
a shared secret (drives the view tag and the address) and an anonymous
ciphertext (the announcement is public). The generic layer states both as
*outcomes* over an arbitrary KEM:

| Obligation | Lean | Status |
|---|---|---|
| KEM interface (`keygen`/`encaps`/`decaps`) | `KEMScheme` | VCVio, nothing to prove |
| IND-CCA | `KEMProfile.indCcaAssumed` | stated as a named bound |
| ANO-CCA | `KEMProfile.anoCcaAssumed` | stated as a named bound |
| unlinkability ≤ those terms | `KEM.unlinkAdvantage_le_of_profile` | **proved** |

So the scheme is KEM-agnostic exactly to the extent it meets this schema. A new
KEM plugs in by supplying an `indCcaAssumed` / `anoCcaAssumed` witness; the
unlinkability bound is reused unchanged. See `docs/flexible-kem-schema.md` for
the plain-English form and `docs/research/kem-agility.md` for the protocol
mechanics of an actual swap.

## 2. The hybrid result (the part worth reviewing)

For a **parallel** hybrid — X-Wing's shape, both ciphertexts published — the
following are proved for an arbitrary pair of KEMs, with no assumption:

```
KEM.anonAdvantage_parallel_le_sum_uncond :
  anonAdvantage (parallel kem₁ kem₂ …) adv
    ≤ anonAdvantage kem₁ (redAdv₁ kem₂ adv) + anonAdvantage kem₂ (redAdv₂ kem₁ adv)

KEM.anonAdvantage_parallel_le_of_freeRider₁ :
  (free rider on leg 1)
    → anonAdvantage (parallel kem₁ kem₂ …) adv
        ≤ anonAdvantage kem₂ (redAdv₂ kem₁ adv)

KEM.anonAdvantage_eq_zero_of_freeRider :
  (free rider on leg 1) → anonAdvantage kem₁ (redAdv₁ kem₂ adv) = 0

KEM.anonAdvantage_parallel_eq₂ :
  anonAdvantage (parallel kem₁ kem₂ …) (projAdv₂ adv₂)
    = anonAdvantage kem₂ adv₂
```

`redAdv₁`/`redAdv₂` are **named, concrete** reduction adversaries — each
*samples both legs* and simulates the other, so the bound holds for hybrid
adversaries that correlate their verdict across legs. There is no projection of
the hybrid adversary onto one leg.

The operational reading is the theorem, not an opinion: **a parallel hybrid's
anonymity is an AND of its legs.** A leg whose ciphertext does not depend on the
recipient (a DH/ephemeral-public-key leg) contributes exactly zero, so X-Wing's
anonymity equals its ML-KEM leg's. The hybrid hedges *confidentiality* (an OR:
the shared secret stays pseudorandom if either leg's does) but cannot manufacture
unlinkability. `CiphertextFreeRider` is that recipient-independence condition,
and it is witnessed (a genuine DH-shaped KEM satisfies it) and negatively
controlled (a recipient-embedding KEM fails it).

## 3. What is assumed, and the one honest gap

The four proved inequalities above are tight and assumption-free. The *ε*
wrappers (`KEMProfile.anoCcaAssumed ε`, and any theorem concluding `≤ ε`) carry
a caveat the reviewer should see stated plainly:

> As written, `anoCcaAssumed : ∀ adv, advantage adv ≤ ε` quantifies over **every**
> Lean function, and the `ProbComp` runtime has no cost model. An unbounded
> adversary can decide membership in a ciphertext image and win with advantage
> near 1, so no useful `ε` satisfies the predicate, and the ε-wrapped theorems
> are in practice vacuous.

This is a known, documented limitation, not a hidden one. The fix is to bound
the adversary (a query budget in the `countAllHashes`/`WriterT` idiom VCVio
already uses). Until then, **cite the per-adversary reductions**
(`anonAdvantage_parallel_le_of_freeRider₁`, `_le_sum_uncond`), which compare
adversaries to adversaries and need no ε at all.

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
3. **The ε vacuity.** Is the query-budget restatement the right fix, and is it
   worth doing before citing this externally at all?

## 5. How to check

```sh
cd lean && lake build          # v4.36.0, VCVio de1c84d6
# axiom audit is in-build: Axioms.lean guards every theorem above
```

The modules in scope: `Advantage`, `Games`, `KEMAnonymity`, `HybridKEM`,
`KEMProfile` (plus the unchanged unlinkability game they build on). Nothing here
imports a spending-side or wire-format module; this is the receiving-side
security argument only.
