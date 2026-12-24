import PqStealth.Hybrid.HybridKEM.FreeRider
import PqStealth.Hybrid.HybridKEM.FreeRiderCondition
import PqStealth.Hybrid.HybridKEM.Parallel
import PqStealth.Hybrid.HybridKEM.SumBound
import PqStealth.KEM.KEMAnonymity.Basic
import PqStealth.KEM.KEMAnonymity.Oracle
import PqStealth.KEM.KEMAnonymity.StealthScheme
import PqStealth.KEM.KEMProfile
import PqStealth.MLKEM.MLKEM
import PqStealth.Scheme.Scheme3

/-!
# Legacy ML-KEM-768 ANO-CCA assumption in the earlier EIP draft

The earlier published EIP-8441 Draft's Security Considerations staked scheme
3 announcement privacy on a *stated assumption*:

> `schemeId` 3 therefore assumes that ML-KEM-768 is ANO-CCA (anonymous under
> chosen-ciphertext attack) as well as IND-CCA. FIPS 203 does not claim
> anonymity.

Nothing here proves ANO-CCA for ML-KEM-768: that is the open FO/ROM lift of
`docs/active-security/fo-anonymity-lift.md` (Maram–Xagawa shape). This module records the
earlier draft's legacy 768 assumption and proves bounds in terms of it; it
does not establish an active schemeId-3 ML-KEM-1024 theorem.

The assumption is the *value* `KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp A`
for the named adversary `A` that each reduction below constructs from the scheme-3
adversary. A bound on that value is what the ERC asserts; a consumer supplies it from the
ERC, or from a future reduction to MLWE, and every statement here is a bound *through*
that term. There is no `Prop` of the form "every adversary has advantage at most `ε`": it
holds for a real KEM only at a trivial `ε` (see `KEMProfile`), and a query budget would
not change that. There is also no bundle for the three CRYPTREC side conditions (strong
collision-freeness, strong disjoint-simulatability, correctness): they were `True`
placeholders carrying no content, and they return when a concrete statement exists to put
in them.

What is proved vs open:

* **Proved (ciphertext level):** the hybrid-anonymity collapse.
  `KEM.parallel` composes the ECDH leg with the ML-KEM leg via `combine`.
  Bao–Pan (PKC 2026, eprint 2026/396) Remark 1 shows parallel-hybrid anonymity is an
  *AND*, and Lemma 4 shows the ephemeral classical leg is recipient-independent, so the
  AND collapses to ML-KEM anonymity at the ciphertext-only (CPA) game `anonAdvantage`.
  That collapse is `hybrid768_anonAdvantage_le_anoCca`: under
  `CiphertextFreeRider ecdhKem`, the hybrid's `anonAdvantage` is at most the ANO-CCA
  advantage of the named adversary
  `(KEM.unlinkToANO (KEM.redAdv₂ ecdhKem adv)).toANO_CCA`.

  The proof is the parallel sum bound of `HybridKEM`
  (`anonAdvantage_parallel_le_of_freeRider₁`): the leg-1 term is zero for a free rider,
  and the leg-2 term is the CPA advantage of the simulating reduction `redAdv₂`, which
  the CPA → CCA bridge (`KEMProfile.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`) turns
  into an ANO-CCA advantage against `mlkem768KEM`. No projection of the hybrid adversary
  onto a leg is involved.

  The Lemma-4 recipient-independence is the named `CiphertextFreeRider` predicate, taken
  as an explicit premise. Without it the bound is false for legs whose `encaps pk` embeds
  `pk` in the ciphertext.

  What this does **not** cover: a CCA-level hybrid game (a decapsulation oracle for the
  *hybrid*), which needs the decapsulation-oracle simulation of
  `docs/active-security/cca-hybrid-anonymity.md`.
* **Legacy ML-KEM-768 scheme-3 capstone (proved):**
  `legacy768_scheme3_unlinkAdvantage_le_of_hybrid` fills the capstone's anonymity slot for
  `scheme3HybridKEM spendingPubGen (scheme3ParallelHybrid768 …)`. The spending-key
  wrapper is anonymity-neutral (`scheme3HybridKEM_anonAdvantage_reduce`), so the slot
  reduces to the hybrid collapse above. This is not an active ML-KEM-1024 closed
  unlinkability result.

## Main statements

* `PqStealth.hybrid768_anonAdvantage_le_anoCca`: legacy ML-KEM-768 hybrid collapse (CPA): a
  free-riding ECDH leg adds no anonymity loss
* `PqStealth.legacy768_scheme3_unlinkAdvantage_le_of_hybrid`: legacy ML-KEM-768: the four-term
  capstone with its anonymity slot filled by a named ANO-CCA advantage

## References

* [FIPS203]: ML-KEM-768, for which the standard claims no anonymity
* [MX23]: the shape of the open FO/ROM anonymity lift
* [BP26]: parallel-hybrid anonymity (Remark 1) and the recipient-independent classical leg (Lemma 4)
-/

open OracleComp OracleSpec
open MLKEM MLKEM.Concrete

namespace PqStealth

/-! ## The parallel hybrid at the ML-KEM-768 component -/

/-- The ERC-8441 parallel hybrid over the concrete ML-KEM-768 leg: an abstract
ECDH component, `mlkem768KEM`, and the draft's combiner. This is the KEM whose
anonymity the scheme-3 capstone needs. -/
noncomputable def scheme3ParallelHybrid768
    {ViewingPub ViewingSecret EphemeralPub EcdhSecret : Type}
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (combine : ViewingPub → EncapsulationKey mlkem768 mlkem768Encoding → EphemeralPub →
      Ciphertext mlkem768 mlkem768Encoding → EcdhSecret → SharedSecret → SharedSecret) :
    KEM (ViewingPub × EncapsulationKey mlkem768 mlkem768Encoding)
      (ViewingSecret × DecapsulationKey mlkem768 mlkem768Encoding)
      (EphemeralPub × Ciphertext mlkem768 mlkem768Encoding) SharedSecret :=
  KEM.parallel ecdhKem mlkem768KEM viewingPublicOfSecret encapsulationPublicOfSecret combine

/-- The hybrid's anonymity advantage, the quantity the assumption must bound. -/
noncomputable def hybrid768AnonAdvantage
    {ViewingPub ViewingSecret EphemeralPub EcdhSecret : Type}
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (combine : ViewingPub → EncapsulationKey mlkem768 mlkem768Encoding → EphemeralPub →
      Ciphertext mlkem768 mlkem768Encoding → EcdhSecret → SharedSecret → SharedSecret)
    (adv : StealthScheme.UnlinkAdv (ViewingPub × EncapsulationKey mlkem768 mlkem768Encoding)
      (EphemeralPub × Ciphertext mlkem768 mlkem768Encoding)) : ℝ :=
  (scheme3ParallelHybrid768 ecdhKem viewingPublicOfSecret encapsulationPublicOfSecret
    combine).anonAdvantage adv

/-- **The hybrid collapse: a free-riding ECDH leg adds no anonymity loss.**

If the ECDH leg's ciphertext marginal is recipient-independent, the parallel hybrid's
(CPA) anonymity advantage is at most the ANO-CCA advantage of ML-KEM-768 against the
named adversary `(KEM.unlinkToANO (KEM.redAdv₂ ecdhKem adv)).toANO_CCA`.

Two steps: the parallel sum bound restricted to a free-riding first leg
(`KEM.anonAdvantage_parallel_le_of_freeRider₁`) bounds the hybrid by the ML-KEM leg's
anonymity under the simulating reduction `KEM.redAdv₂`; the CPA → CCA bridge
(`KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`) rewrites that as an ANO-CCA
advantage of the oracle-ignoring embedding. The right-hand side is the quantity ERC-8441
assumes small; this theorem does not bound it.

Scope: this is the CPA, ciphertext-only game. A hybrid game with a live decapsulation
oracle is not covered. -/
theorem hybrid768_anonAdvantage_le_anoCca
    {ViewingPub ViewingSecret EphemeralPub EcdhSecret : Type}
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (combine : ViewingPub → EncapsulationKey mlkem768 mlkem768Encoding → EphemeralPub →
      Ciphertext mlkem768 mlkem768Encoding → EcdhSecret → SharedSecret → SharedSecret)
    (hfree : CiphertextFreeRider ecdhKem)
    (adv : StealthScheme.UnlinkAdv
      (ViewingPub × EncapsulationKey mlkem768 mlkem768Encoding)
      (EphemeralPub × Ciphertext mlkem768 mlkem768Encoding)) :
    hybrid768AnonAdvantage ecdhKem viewingPublicOfSecret encapsulationPublicOfSecret
      combine adv ≤
      KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        ((KEM.unlinkToANO (KEM.redAdv₂ ecdhKem adv)).toANO_CCA (K := SharedSecret)) :=
  calc hybrid768AnonAdvantage ecdhKem viewingPublicOfSecret encapsulationPublicOfSecret
        combine adv
      ≤ KEM.anonAdvantage mlkem768KEM (KEM.redAdv₂ ecdhKem adv) :=
        KEM.anonAdvantage_parallel_le_of_freeRider₁ ecdhKem mlkem768KEM viewingPublicOfSecret
          encapsulationPublicOfSecret combine adv hfree
    _ = KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
          ((KEM.unlinkToANO (KEM.redAdv₂ ecdhKem adv)).toANO_CCA (K := SharedSecret)) :=
        KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO mlkem768KEM _

/-! ## Legacy ML-KEM-768 scheme-3 capstone -/
/-- **Legacy scheme-3 unlinkability over the ML-KEM-768 parallel hybrid.**

The four-term capstone `scheme3_unlinkAdvantage_le_of_anonAdvantage_le` at
`hybridKem := scheme3HybridKEM spendingPubGen (scheme3ParallelHybrid768 …)`, with its
anonymity slot filled by the ANO-CCA advantage of the named ML-KEM-768 adversary
`(KEM.unlinkToANO (KEM.redAdv₂ ecdhKem (scheme3AdvReduce spendingPubGen adv))).toANO_CCA`:
the spending-key wrapper is anonymity-neutral for every adversary
(`scheme3HybridKEM_anonAdvantage_reduce`, an exact equality), and the bare hybrid's
anonymity is at most that advantage (`hybrid768_anonAdvantage_le_anoCca`) under the
free-rider premise on the ECDH leg.

The shared-secret hiding and key-independence terms remain; this fills only the
anonymity slot. This theorem concerns legacy ML-KEM-768 and is not an active
ML-KEM-1024 closed unlinkability result. -/
theorem legacy768_scheme3_unlinkAdvantage_le_of_hybrid
    {SpendingPub ViewingPub ViewingSecret EphemeralPub EcdhSecret ViewTag Address : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (combine : ViewingPub → EncapsulationKey mlkem768 mlkem768Encoding → EphemeralPub →
      Ciphertext mlkem768 mlkem768Encoding → EcdhSecret → SharedSecret → SharedSecret)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (hfree : CiphertextFreeRider ecdhKem)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub (EncapsulationKey mlkem768 mlkem768Encoding))
      (Scheme3Announcement EphemeralPub (Ciphertext mlkem768 mlkem768Encoding) ViewTag
        Address)) :
    (StealthScheme.scheme3
        (scheme3HybridKEM spendingPubGen
          (scheme3ParallelHybrid768 ecdhKem viewingPublicOfSecret encapsulationPublicOfSecret
            combine))
        viewTag stealthAddress).unlinkAdvantage adv ≤
      sharedSecretHiding
          (scheme3HybridKEM spendingPubGen
            (scheme3ParallelHybrid768 ecdhKem viewingPublicOfSecret encapsulationPublicOfSecret
              combine))
          (scheme3Aux viewTag stealthAddress) adv true
        + auxKeyIndependence
          (scheme3HybridKEM spendingPubGen
            (scheme3ParallelHybrid768 ecdhKem viewingPublicOfSecret encapsulationPublicOfSecret
              combine))
          (scheme3Aux viewTag stealthAddress) adv
        + KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
          ((KEM.unlinkToANO (KEM.redAdv₂ ecdhKem
            (scheme3AdvReduce spendingPubGen
              (adv.cipherOf (scheme3Aux viewTag stealthAddress))))).toANO_CCA
            (K := SharedSecret))
        + sharedSecretHiding
          (scheme3HybridKEM spendingPubGen
            (scheme3ParallelHybrid768 ecdhKem viewingPublicOfSecret encapsulationPublicOfSecret
              combine))
          (scheme3Aux viewTag stealthAddress) adv false := by
  refine scheme3_unlinkAdvantage_le_of_anonAdvantage_le _ viewTag stealthAddress adv _ ?_
  rw [scheme3HybridKEM_anonAdvantage_reduce]
  exact hybrid768_anonAdvantage_le_anoCca ecdhKem viewingPublicOfSecret
    encapsulationPublicOfSecret combine hfree _

end PqStealth
