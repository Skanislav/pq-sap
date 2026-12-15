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
| IND-CCA | `IND_CCA_Advantage kem rt adv` | the advantage of a named adversary; no bound for a real KEM yet |
| ANO-CCA | `ANO_CCA_Advantage kem rt adv` | same; the CPA part is reduced to MLWE in `HybridMLKEM` |
| unlinkability ≤ those terms | `KEM.unlinkAdvantage_le_of_anoCca` | **proved**, with the ANO-CCA term the advantage of a named adversary |

Reading note: in the last row the ANO-CCA term is the advantage of an adversary that never queries
the decapsulation oracle, which is equal to the CPA advantage
(`KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`). The ERC's CCA assumption is stronger than
what the unlinkability proof consumes.

So the scheme is KEM-agnostic exactly to the extent it meets this schema. The
*shape* is reusable: a new KEM plugs in by bounding the ANO-CCA advantage of the named
adversary through its own reduction. No such bound exists yet for ML-KEM-768 at the CCA
level (§3), so treat this as the interface, not as a finished bound. See
`docs/flexible-kem-schema.md` for the plain-English form and
`docs/research/kem-agility.md` for the protocol mechanics of an actual swap.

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

The operational reading: **a parallel hybrid's ciphertext anonymity is an AND of
its legs.** `_eq₂` gives the lower bound (any leg-2 break is a hybrid break with
the same advantage); the sum bound gives the upper bound. A leg whose ciphertext
does not depend on the recipient (a DH/ephemeral-public-key leg) contributes
exactly zero, so X-Wing's ciphertext anonymity is bounded by its ML-KEM leg's,
up to the cost of the reduction `redAdv₂` — an equality only as a supremum over
adversaries, which the ε forms of §3 cannot express. The hybrid
hedges *confidentiality* (an OR: the shared secret stays pseudorandom if either
leg's does) but cannot manufacture unlinkability. These are CPA-level results;
no CCA hybrid is proved here. `CiphertextFreeRider` is that
recipient-independence condition, and it is witnessed (a genuine DH-shaped KEM
satisfies it) and negatively controlled (a recipient-embedding KEM fails it).

### A concrete instance, with no ε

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

This is a known, documented limitation, not a hidden one. A query budget (the
`countAllHashes`/`WriterT` idiom) does **not** fix it: VCVio's cost models charge
oracle queries only, and the winning adversary needs almost none. ML-KEM's secret
has small coefficients, so given `(ρ, t)` an adversary enumerates `s`, checks
`t - A·s` is small, and decrypts. MLWE is a computational assumption, so a query
count says nothing about it. The meaningful form is a reduction,
`Adv(adv) ≤ f(redAdv adv)`; for ANO-CPA that is `HybridMLKEM`, and for ANO-CCA
it is the open FO lift (`lean/docs/fo-anonymity-lift.md`). Query counting remains
relevant there, for the decapsulation-query term. **Cite the per-adversary reductions**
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
3. **The ε vacuity.** A query budget does not fix it (§3). Is it right to
   present the ε forms as interface only and cite the reductions, and is the
   attack argument in §3 correct?

## 5. How to check

```sh
cd lean && lake build          # v4.36.0, VCVio de1c84d6
# axiom audit is in-build: Axioms.lean guards every theorem above
```

The modules in scope: `Advantage`, `Games`, `KEMAnonymity`, `HybridKEM`,
`KEMProfile` (plus the unchanged unlinkability game they build on). Nothing here
imports a spending-side or wire-format module; this is the receiving-side
security argument only.
