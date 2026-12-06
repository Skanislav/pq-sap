import PqStealth.Scheme3
import PqStealth.MLKEM
import PqStealth.KEMProfile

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
* **Proved (ciphertext level):** the hybrid-anonymity collapse.
  `KEM.parallel` composes the ECDH leg with the ML-KEM leg via `combine`.
  Bao–Pan (PKC 2026, eprint 2026/396) Remark 1 shows parallel-hybrid anonymity
  is an *AND*, and Lemma 4 shows the ephemeral classical leg is
  recipient-independent, so the AND collapses to ML-KEM anonymity at the
  ciphertext-only (CPA) game `anonAdvantage`. That collapse is
  `hybrid768_anonAdvantage_le_epsANO`: under `CiphertextFreeRider ecdhKem`
  and `mlkem768ANOCCA_assumed epsilonANO`, the hybrid's `anonAdvantage` is at
  most `epsilonANO`, so the assumed implication
  `hybrid768_anonAdvantage_le_assumed` holds at `epsilonBad = 0`
  (`hybrid768_anonAdvantage_le_assumed_zero`).

  The proof is the three-hybrid sum bound of `HybridKEM`
  (`anonAdvantage_parallel_le_sum`): the leg-1 term is zero for a free rider
  (`anonAdvantage_eq_zero_of_freeRider`), and the leg-2 term is the CPA
  advantage of the simulating reduction `redAdv₂`, which the CPA → CCA bridge
  (`KEMProfile.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`) turns into an
  ANO-CCA advantage against `mlkem768KEM`, bounded by the assumption. No
  projection of the hybrid adversary onto a leg is involved.

  The Lemma-4 recipient-independence is the named `CiphertextFreeRider`
  predicate, taken as an explicit premise. Without it the bound is false for
  legs whose `encaps pk` embeds `pk` in the ciphertext.

  What this does **not** cover: a CCA-level hybrid game (a decapsulation
  oracle for the *hybrid*), which would need the decap-oracle simulation of
  `docs/fo-anonymity-lift.md`. The game bounded here is the one the scheme-3
  capstone consumes (`hybridKem.anonAdvantage`), and `mlkem768ANOCCA_assumed`
  itself remains an assumption.
* **Proved (scheme-3 capstone, instantiated):**
  `scheme3_unlinkAdvantage_le_of_hybrid768` fills the capstone's anonymity slot
  for `scheme3HybridKEM spendingPubGen (scheme3ParallelHybrid768 …)`. The
  spending-key wrapper is anonymity-neutral
  (`scheme3HybridKEM_anonAdvantage_reduce`), so the slot reduces to the hybrid
  collapse above. It inherits that collapse's `epsilonANO` caveat.
-/

open OracleComp OracleSpec
open MLKEM MLKEM.Concrete

namespace PqStealth

/-! ## The named assumption -/

/-- ERC-8441's stated ANO-CCA assumption on ML-KEM-768, as a `Prop`.

**Read the quantification carefully — as stated this is not the ERC's
assumption.** It quantifies over *every* `ANO_CCA_Adversary`, and
`ProbCompRuntime.probComp` is the identity runtime with no cost model, so an
adversary here is any Lean function with unbounded computational power. Under
that reading an adversary can decide membership in `encaps pk₀`'s image and win
with advantage near 1, so no useful `epsilonANO` satisfies the predicate, and
any theorem taking it as a hypothesis is vacuous.

That gap is real and unfixed: a faithful version must bound the adversary's
resources, e.g. by a query budget in the style of
`VCVio.HashSig.SLHDSA.countAllHashes` (a `WriterT` cost oracle) or by an
explicit `IsTotalQueryBound`-style hypothesis. Until then, prefer the
**per-adversary reductions** (e.g.
`KEM.anonAdvantage_parallel_le_of_freeRider₁`), which compare adversaries to
adversaries and are tight without any such assumption — see
`hybrid768_anonAdvantage_le_epsANO`'s docstring for the same caveat.

The game itself is the two-key, Bool-keyed decapsulation-oracle game of
`KEMAnonymity.OracleGames` (`ANO_CCA_Advantage`) over the base uniform oracle
spec. -/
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

/-- **The hybrid-anonymity reduction, as an implication.** Proved at
`epsilonBad = 0` by `hybrid768_anonAdvantage_le_assumed_zero`; the `epsilonBad`
slot is kept so a consumer can state a looser bound.

* The quantity bounded here is `anonAdvantage`, the **ciphertext-only CPA**
  anonymity game of `KEMAnonymity.AnonExp` — it has no decapsulation oracle.

* The `hfree : CiphertextFreeRider ecdhKem` hypothesis is load-bearing, not
  decoration: without it the statement is false for instantiations whose
  `encaps pk` embeds `pk` in the ciphertext, since such a leg leaks the
  recipient outright. With it the classical leg is an anonymity free-rider,
  which is the Bao–Pan Lemma 4 condition. -/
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

/-- **The hybrid collapse: a free-riding ECDH leg adds no anonymity loss.**

If the ECDH leg's ciphertext marginal is recipient-independent and ML-KEM-768 is
ANO-CCA to `epsilonANO`, the parallel hybrid's (CPA) anonymity advantage is at
most `epsilonANO`.

Three steps: the parallel sum bound restricted to a free-riding first leg
(`KEM.anonAdvantage_parallel_le_of_freeRider₁`) bounds the hybrid by the
ML-KEM leg's anonymity under the simulating reduction `KEM.redAdv₂`; the
CPA → CCA bridge (`KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`) rewrites
that as an ANO-CCA advantage of the oracle-ignoring embedding; the assumption
bounds it.

**The interesting content is step one, not this theorem.** Step one is a tight
per-adversary reduction: it exhibits, for each hybrid adversary, a concrete
leg-2 adversary with at least that advantage. This theorem wraps it in
`epsilonANO`, which is only as meaningful as `mlkem768ANOCCA_assumed` — and that
predicate, as stated, quantifies over adversaries with no resource bound (see
its docstring), so no useful `epsilonANO` satisfies it and this inequality is
in practice vacuous. Quote
`KEM.anonAdvantage_parallel_le_of_freeRider₁` when the claim has to hold up;
quote this one only with the caveat attached.

Scope: this is the CPA, ciphertext-only game. A hybrid game with a live
decapsulation oracle is not covered. -/
theorem hybrid768_anonAdvantage_le_epsANO
    {ViewingPub ViewingSecret EphemeralPub EcdhSecret : Type}
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (combine : ViewingPub → EncapsulationKey mlkem768 mlkem768Encoding → EphemeralPub →
      Ciphertext mlkem768 mlkem768Encoding → EcdhSecret → SharedSecret → SharedSecret)
    (epsilonANO : ℝ)
    (hfree : CiphertextFreeRider ecdhKem)
    (hANO : mlkem768ANOCCA_assumed epsilonANO)
    (adv : StealthScheme.UnlinkAdv
      (ViewingPub × EncapsulationKey mlkem768 mlkem768Encoding)
      (EphemeralPub × Ciphertext mlkem768 mlkem768Encoding)) :
    hybrid768AnonAdvantage ecdhKem viewingPublicOfSecret encapsulationPublicOfSecret
      combine adv ≤ epsilonANO :=
  calc hybrid768AnonAdvantage ecdhKem viewingPublicOfSecret encapsulationPublicOfSecret
        combine adv
      ≤ KEM.anonAdvantage mlkem768KEM (KEM.redAdv₂ ecdhKem adv) :=
        KEM.anonAdvantage_parallel_le_of_freeRider₁ ecdhKem mlkem768KEM viewingPublicOfSecret
          encapsulationPublicOfSecret combine adv hfree
    _ = KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
          ((KEM.unlinkToANO (KEM.redAdv₂ ecdhKem adv)).toANO_CCA (K := SharedSecret)) :=
        KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO mlkem768KEM _
    _ ≤ epsilonANO := hANO _

/-- **The assumed implication holds at `epsilonBad = 0`.** The named arrow
`hybrid768_anonAdvantage_le_assumed` is no longer an assumption: it is
`hybrid768_anonAdvantage_le_epsANO` with the slack slot set to zero. -/
theorem hybrid768_anonAdvantage_le_assumed_zero
    {ViewingPub ViewingSecret EphemeralPub EcdhSecret : Type}
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (combine : ViewingPub → EncapsulationKey mlkem768 mlkem768Encoding → EphemeralPub →
      Ciphertext mlkem768 mlkem768Encoding → EcdhSecret → SharedSecret → SharedSecret)
    (epsilonANO : ℝ) :
    hybrid768_anonAdvantage_le_assumed ecdhKem viewingPublicOfSecret
      encapsulationPublicOfSecret combine epsilonANO 0 := by
  intro hfree adv hANO
  rw [add_zero]
  exact hybrid768_anonAdvantage_le_epsANO ecdhKem viewingPublicOfSecret
    encapsulationPublicOfSecret combine epsilonANO hfree hANO adv

/-! ## The scheme-3 capstone, instantiated -/

/-- **Scheme-3 unlinkability over the ML-KEM-768 parallel hybrid.**

The four-term capstone `scheme3_unlinkAdvantage_le_of_anonAdvantage_le` at
`hybridKem := scheme3HybridKEM spendingPubGen (scheme3ParallelHybrid768 …)`,
with its anonymity slot discharged to `epsilonANO`: the spending-key wrapper is
anonymity-neutral for every adversary (`scheme3HybridKEM_anonAdvantage_reduce`,
an exact equality), and the bare hybrid's anonymity is at most `epsilonANO`
(`hybrid768_anonAdvantage_le_epsANO`) under the free-rider premise on the ECDH
leg and the ANO-CCA assumption on ML-KEM-768.

The two shared-secret hiding terms and the key-independence term are left as
they are; this theorem fills only the anonymity slot.

**Same caveat as `hybrid768_anonAdvantage_le_epsANO`.** `mlkem768ANOCCA_assumed`
quantifies over adversaries with no resource bound (see its docstring), so no
useful `epsilonANO` satisfies it and this bound inherits that vacuity. The
non-vacuous content is the chain of per-adversary steps: the scheme-3
adversary's `cipherOf` projection maps through `scheme3AdvReduce` and
`KEM.redAdv₂` to a concrete ML-KEM-768 anonymity adversary
(`KEM.anonAdvantage_parallel_le_of_freeRider₁`). The anonymity game is the CPA,
ciphertext-only one; no hybrid decapsulation oracle is modelled. -/
theorem scheme3_unlinkAdvantage_le_of_hybrid768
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
    (epsilonANO : ℝ)
    (hfree : CiphertextFreeRider ecdhKem)
    (hANO : mlkem768ANOCCA_assumed epsilonANO)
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
        + epsilonANO
        + sharedSecretHiding
          (scheme3HybridKEM spendingPubGen
            (scheme3ParallelHybrid768 ecdhKem viewingPublicOfSecret encapsulationPublicOfSecret
              combine))
          (scheme3Aux viewTag stealthAddress) adv false := by
  refine scheme3_unlinkAdvantage_le_of_anonAdvantage_le _ viewTag stealthAddress adv
    epsilonANO ?_
  rw [scheme3HybridKEM_anonAdvantage_reduce]
  exact hybrid768_anonAdvantage_le_epsANO ecdhKem viewingPublicOfSecret
    encapsulationPublicOfSecret combine epsilonANO hfree hANO _

/-! ## `CiphertextFreeRider` is a real constraint: a witness and a negative control

The hypothesis is easy to mis-state — the first attempt at it compared the whole
`(C, K)` pair, which no usable KEM satisfies, and the second made the measurable
structure a parameter, which made it vacuously true. Both would have been caught
by asking whether the predicate is *inhabited* and whether it *fails* where it
should. These two declarations are that check, kept in-tree so the next
formulation change trips over them.

This mirrors the negative-control discipline of `Controls.lean`.
-/

/-- A Diffie–Hellman-shaped KEM with a genuine key type: `encaps pk = (r, dh r pk)`.
The published ciphertext is the ephemeral public key `r`, drawn with no reference
to `pk`; the shared secret is an arbitrary `dh r pk`, so it is free to depend on
the recipient in any way. That asymmetry is the whole point — and it is what an
earlier version of this file got wrong, by giving `dh` a singleton key type, which
made the "the secret does depend on `pk`" claim inexpressible. -/
def dhShapeKEM (G PK : Type) [Inhabited PK] (draw : ProbComp G) (dh : G → PK → G) :
    KEM PK PK G G where
  keygen := pure (default, default)
  encaps := fun pk => do let r ← draw; pure (r, dh r pk)
  decaps := fun _ _ => pure none

/-- **The free-rider property is inhabited.** For a `dhShapeKEM`, the ciphertext
marginal is `draw` regardless of the recipient, while the shared secret may be
any function of both — the predicate constrains only the ciphertext. -/
theorem dhShapeKEM_freeRider (G PK : Type) [Inhabited PK] (draw : ProbComp G)
    (dh : G → PK → G) : CiphertextFreeRider (dhShapeKEM G PK draw dh) := by
  intro _ pk pk'
  simp only [dhShapeKEM, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind]

/-- A KEM that embeds the recipient in its ciphertext: `encaps pk = ((r, pk), r)`.
Its ciphertext marginal plainly does depend on `pk`. -/
def pkEmbeddingKEM (draw : ProbComp Bool) : KEM Bool Bool (Bool × Bool) Bool where
  keygen := pure (true, true)
  encaps := fun pk => do let r ← draw; pure ((r, pk), r)
  decaps := fun _ _ => pure none

/-- **Negative control.** A recipient-embedding KEM is *not* a free rider — the
reason the hypothesis is load-bearing rather than decorative. This is also the
counterexample that shows why the earlier "any `ecdhKem` will do" phrasing was
false. -/
theorem pkEmbeddingKEM_not_freeRider :
    ¬ CiphertextFreeRider (pkEmbeddingKEM (pure true)) := by
  intro h
  have hh := h true false
  simp only [pkEmbeddingKEM, map_eq_bind_pure_comp, Function.comp_def,
    pure_bind, evalDist_pure] at hh
  have := congrArg (fun μ : MeasureTheory.Measure (Bool × Bool) => μ {((true, true))}) hh
  simp at this

end PqStealth
