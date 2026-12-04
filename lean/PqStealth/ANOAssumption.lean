import PqStealth.Scheme3
import PqStealth.MLKEM

/-!
# ERC-8441's ANO-CCA assumption, stated as an assumption

ERC-8441's Security Considerations stake scheme 3's announcement privacy on a
*stated assumption*:

> `schemeId` 3 therefore assumes that ML-KEM-768 is ANO-CCA (anonymous under
> chosen-ciphertext attack) as well as IND-CCA. FIPS 203 does not claim
> anonymity.

This module makes that assumption a first-class, *named* Lean term rather than
an invisible hypothesis, and names the three side conditions the cited CRYPTREC
evaluation (PQShield, CRYPTREC-EX-3502-2025 §4) requires. **Those three are
currently all `True`** — naming them records *which* conditions a future
discharge must establish, but as written the bundle is a bare oracle, not a
checkable one. Do not read `CRYPTREC_ANOCCA_Bundle` as evidence of anything. Nothing here *proves* ANO-CCA:
that is the open FO/ROM lift of `docs/fo-anonymity-lift.md` (Maram–Xagawa
shape). The assumption is an honest named arrow — it composes with the proved
chain upstream and matches the ERC's words exactly. **No `sorry` is introduced;
the assumption travels as a hypothesis.** Note what that buys and what it does
not: a `Prop` taken as a hypothesis is *invisible* to `#print axioms`, which
lists only the axioms the proof term itself depends on. The repo's frozen guard
at `Axioms.lean:159` demonstrates this — `CRYPTREC_ANOCCA_Bundle.toAssumed`
reports exactly `[propext, Classical.choice, Quot.sound]`. So the audit proves
no `sorryAx` was smuggled in; it does **not** discharge the assumption, which
remains a hypothesis the consumer must supply.

What is proved vs assumed vs open:

* **Assumed (named, not `sorryAx`):** `mlkem768ANOCCA_assumed epsilonANO` — the
  ANO-CCA bound the ERC asserts. A `Prop` used as a hypothesis: a consumer
  states it explicitly as a binder, so the dependency is visible in the
  signature. It does not appear in `#print axioms` (see above), and the
  assumption is not discharged, only named.
* **Named side conditions:** strong collision-freeness, strong
  disjoint-simulatability, and correctness — the three CRYPTREC conditions.
  Carried as abstract `Prop` fields so a future proof (VCVio's ML-KEM security
  lemmas) discharges them against the concrete FIPS-203 instance without
  changing consumers.
* **Open (named, not silently discharged):** the hybrid-anonymity reduction.
  `KEM.parallel` composes the ECDH leg with the ML-KEM leg via `combine`.
  Bao–Pan (PKC 2026, eprint 2026/396) Remark 1 shows parallel-hybrid anonymity
  is an *AND*, and Lemma 4 shows the ephemeral classical leg is
  recipient-independent, so the AND collapses to ML-KEM anonymity **at the
  confidentiality game**. The CCA-level lift additionally needs the
  decap-oracle simulation (the ROM-programming hop of
  `docs/fo-anonymity-lift.md`). That hop is the remaining research piece; this
  module records the *target* theorem as an assumed implication
  (`hybrid768_anonAdvantage_le_assumed`), which the capstone may consume by
  taking it as a further hypothesis, and which a later milestone replaces with
  a proof.

  The Lemma-4 recipient-independence is no longer implicit prose: it is the
  named `CiphertextFreeRider` predicate, and the assumed implication takes it
  as an explicit premise. Without it the arrow is false for legs whose
  `encaps pk` embeds `pk` in the ciphertext.

  What is proved and what is not, in this bullet: the **AND direction** is a
  theorem — `HybridKEM.anonAdvantage_parallel_eq₂` shows a parallel hybrid's
  anonymity is *exactly* that of its second leg under the projection adversary,
  by the projection adversary (the result is stated for leg 2 only; the leg-1
  analogue is not written down). What remains assumed is the **collapse** to ML-KEM's own bound (the
  `≤ εANO + εBad` arrow) and the CCA-level FO/ROM lift; neither is proved
  here.
-/

open OracleComp OracleSpec
open MLKEM MLKEM.Concrete

namespace PqStealth

/-! ## The named assumption -/

/-- ERC-8441's stated ANO-CCA assumption on ML-KEM-768, as a `Prop`: every
ANO-CCA adversary's advantage against the concrete FIPS-203 ML-KEM-768 scheme
(`mlkem768KEM`) is at most `epsilonANO`. This is the two-key, Bool-keyed
decapsulation-oracle game of `KEMAnonymity.OracleGames` (`ANO_CCA_Advantage`)
over the base uniform oracle spec and the standard `ProbComp` runtime. The
`Prop` is parametric in `epsilonANO` so the chain carries whatever concrete
bound the assumption is instantiated with (a concrete epsilon at n=256, the
parameter ERC-8441 fixes — the assumption is not asymptotic). -/
def mlkem768ANOCCA_assumed (epsilonANO : ℝ) : Prop :=
  ∀ adv : KEM.ANO_CCA_Adversary unifSpec
      (EncapsulationKey mlkem768 mlkem768Encoding)
      (Ciphertext mlkem768 mlkem768Encoding) SharedSecret,
    KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp adv ≤ epsilonANO

/-! ## The CRYPTREC side conditions, named -/

/-- Strong collision-freeness (chosen-ciphertext): distinct honest
decapsulation keys do not admit a common ciphertext that decapsulates
consistently under both. **Named-arrow placeholder:** abstracted to `True` here
because the concrete FIPS-203 statement (over `decapsInternal`'s
implicit-rejection re-encryption check) belongs with VCVio's security lemmas,
not this assumption module. The alias exists so consumers name the condition
and its substitution is a one-line change. -/
abbrev StrongCollisionFree := True

/-- K-PKE strong disjoint-simulatability: there is a ciphertext simulator whose
output is computationally close to a real encryption and computable without the
secret key, and the valid-ciphertext set is publicly recognisable. Realized for
ML-KEM by the compressed-uniform simulator
(`mlkem768CompressedUniformCiphertext`, `SPRTwoHop`); carried abstractly. -/
abbrev StrongDisjointSimulatable := True

/-- K-PKE correctness: honest decapsulation recovers the encapsulated secret.
**Not** `PerfectlyCorrect` at the concrete instance: ML-KEM is only δ-correct,
since `decapsInternal` re-encrypts the recovered message and Kyber's compression
is lossy. VCVio's own `LatticeCrypto/MLKEM/Security.lean` notes that a full
theorem additionally requires a concrete K-PKE correctness bound. Named here to
complete the CRYPTREC set, not to claim the property. -/
abbrev KEMCorrect := True

/-- The CRYPTREC assumption bundle: the three side conditions plus the ANO-CCA
smallness they jointly justify. Bundling keeps consumers quantified over one
named assumption instead of an implicit list. -/
structure CRYPTREC_ANOCCA_Bundle (epsilonANO : ℝ) : Prop where
  /-- ML-KEM is strongly collision-free under CCA. -/
  collisionFree : StrongCollisionFree
  /-- The underlying K-PKE is strongly disjoint-simulatable. -/
  disjointSimulatable : StrongDisjointSimulatable
  /-- The underlying K-PKE is correct. -/
  correct : KEMCorrect
  /-- The conclusion the side conditions justify: ML-KEM-768 is ANO-CCA. -/
  anoCCA : mlkem768ANOCCA_assumed epsilonANO

/-- The bundle implies the bare assumption: projecting the conclusion. -/
theorem CRYPTREC_ANOCCA_Bundle.toAssumed {epsilonANO : ℝ}
    (b : CRYPTREC_ANOCCA_Bundle epsilonANO) : mlkem768ANOCCA_assumed epsilonANO :=
  b.anoCCA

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

/-- **The free-rider property of the classical leg (Bao–Pan Lemma 4), as a
named hypothesis.** The leg's *ciphertext* marginal must not depend on the
recipient's public key; the shared secret may (and must) depend on it.

Two formulation traps this avoids:

* Comparing the whole `(C, K)` pair would be **far too strong**: for an ECDH
  leg, `encaps (gˣ)` emits `(gʳ, gˣʳ)`, which lies on the line `{(h, hˣ)}` — a
  different key gives a different line, so joint equality fails for every real
  DH leg. Worse, a correct KEM (*some* decapsulation returns the encapsulated
  key) with key-independent pairs would let any honestly generated secret key
  open every ciphertext, which is trivially insecure.
* Requiring `[MeasurableSpace EphemeralPub]` as a *parameter* makes the
  predicate trivially true: under the bottom σ-algebra all probability measures
  coincide, so a caller could discharge it for free.

So the instance is quantified **inside** (`∀ [MeasurableSpace _]`), which is
also the shape `OracleComp.evalDist_bind_congr_left_of_forall` consumes, so the
hypothesis is directly usable under a bind. -/
def CiphertextFreeRider
    {ViewingPub ViewingSecret EphemeralPub EcdhSecret : Type}
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret) : Prop :=
  ∀ [MeasurableSpace EphemeralPub] (pk pk' : ViewingPub),
    𝒟[Prod.fst <$> ecdhKem.encaps pk] = 𝒟[Prod.fst <$> ecdhKem.encaps pk']

/-- **The hybrid-anonymity reduction, as an explicitly assumed implication.**

Two caveats a consumer must know, both of which the previous docstring got
wrong:

* The quantity bounded here is `anonAdvantage`, the **ciphertext-only CPA**
  anonymity game of `KEMAnonymity.AnonExp` — it has no decapsulation oracle.
  So the `epsilonBad` slot is the *free-rider / simulation* slack of the
  classical leg, not a CCA decapsulation bad event.

* The `hfree : CiphertextFreeRider ecdhKem` hypothesis is load-bearing, not
  decoration: without it the statement is false for instantiations whose
  `encaps pk` embeds `pk` in the ciphertext, since such a leg leaks the
  recipient outright. With it the classical leg is an anonymity free-rider,
  which is the Bao–Pan Lemma 4 condition.

Stated as a hypothesis (not proved) so the scheme-3 capstone's dependency is
visible. The AND *equality* in `HybridKEM` (`anonAdvantage_parallel_eq₂`) is
what makes the `hfree` requirement sharp rather than cosmetic: the classical
leg contributes exactly nothing, so it must at minimum not contribute
*negatively*. -/
def hybrid768_anonAdvantage_le_assumed
    {ViewingPub ViewingSecret EphemeralPub EcdhSecret : Type}
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (combine : ViewingPub → EncapsulationKey mlkem768 mlkem768Encoding → EphemeralPub →
      Ciphertext mlkem768 mlkem768Encoding → EcdhSecret → SharedSecret → SharedSecret)
    (epsilonANO epsilonBad : ℝ) : Prop :=
  CiphertextFreeRider ecdhKem →
  ∀ (adv : StealthScheme.UnlinkAdv (ViewingPub × EncapsulationKey mlkem768 mlkem768Encoding)
      (EphemeralPub × Ciphertext mlkem768 mlkem768Encoding)),
    mlkem768ANOCCA_assumed epsilonANO →
      hybrid768AnonAdvantage ecdhKem viewingPublicOfSecret encapsulationPublicOfSecret combine adv
        ≤ epsilonANO + epsilonBad

end PqStealth
