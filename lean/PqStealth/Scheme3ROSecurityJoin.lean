import PqStealth.MLKEM
import PqStealth.Scheme3ROSecurity

/-! Passive Scheme 3 announcements in the fixed-function and lazy-oracle models.

The fixed-function theorems concern `scheme3HybridKEMROWith`; they do not identify a
deterministic function with an ideal random oracle. The `LazyOracle` section separately
connects an oracle-aware announcement game to the shared-oracle model. Neither model includes
client-side decapsulation or match/no-match feedback, and neither proves full protocol CCA
security.
-/

open OracleComp OracleSpec

namespace PqStealth
namespace Scheme3ROSecurityJoin

variable {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub
  KemCiphertext EcdhSecret KemSecret HybridSecret ViewTag Address : Type}

variable [SampleableType HybridSecret] [DecidableEq ViewTag] [DecidableEq Address]

variable (spendingPubGen : ProbComp SpendingPub)
  (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
  (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
  (viewingPublicOfSecret : ViewingSecret → ViewingPub)
  (encapsulationPublicOfSecret : DecapsulationKey → EncapsulationKey)
  (h : ViewingPub × EncapsulationKey × EphemeralPub × KemCiphertext × EcdhSecret × KemSecret →
    HybridSecret)
  (viewTag : HybridSecret → ViewTag)
  (stealthAddress : SpendingPub → HybridSecret → Address)
  (adv : StealthScheme.UnlinkAdv
    (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address))

omit [SampleableType HybridSecret] in
/-- The actual Scheme 3 passive experiment is the full-announcement no-query
`StealthScheme.ofKEMFull` experiment for its fixed-oracle hybrid KEM. -/
theorem announcement_unlinkExp_eq_ofKEMFull :
    (StealthScheme.scheme3
      (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
        encapsulationPublicOfSecret h) viewTag stealthAddress).UnlinkExp adv =
    (StealthScheme.ofKEMFull
      (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
        encapsulationPublicOfSecret h) (scheme3Aux viewTag stealthAddress)).UnlinkExp adv := rfl

/-- The branch-wise real-or-random announcement game has exactly the output distribution
of the named IND-CPA reduction against the actual fixed-oracle Scheme 3 KEM. -/
theorem announcement_ror_evalDist_eq_indCpa (b : Bool) :
    𝒟[rorGame
      (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
        encapsulationPublicOfSecret h) (scheme3Aux viewTag stealthAddress) adv b] =
    𝒟[KEMScheme.IND_CPA_Game ProbCompRuntime.probComp
      (indCpaAdv
        (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
          encapsulationPublicOfSecret h) (scheme3Aux viewTag stealthAddress) adv b)] := by
  rw [evalDist_rorGame_eq_normalForm, indCpaGame_evalDist_eq_normalForm]

/-- Each branch's announcement shared-secret hiding term is exactly the advantage
of its named KEM IND-CPA reduction. -/
theorem announcement_sharedSecretHiding_eq_indCpa (b : Bool) :
    sharedSecretHiding
      (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
        encapsulationPublicOfSecret h) (scheme3Aux viewTag stealthAddress) adv b =
    (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
      (indCpaAdv
        (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
          encapsulationPublicOfSecret h) (scheme3Aux viewTag stealthAddress) adv b)).toReal :=
  sharedSecretHiding_eq_indCpaAdvantage _ _ adv b

/-- Passive announcement unlinkability is bounded by the two named hybrid-KEM IND-CPA
reductions, auxiliary-data key dependence, and ciphertext anonymity. The latter two terms
remain explicit assumptions to be bounded separately; this is not a CCA statement. -/
theorem announcement_unlinkAdvantage_le_indCpa :
    (StealthScheme.scheme3
      (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
        encapsulationPublicOfSecret h) viewTag stealthAddress).unlinkAdvantage adv ≤
      (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
        (indCpaAdv
          (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
            encapsulationPublicOfSecret h) (scheme3Aux viewTag stealthAddress) adv true)).toReal +
      auxKeyIndependence
        (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
          encapsulationPublicOfSecret h) (scheme3Aux viewTag stealthAddress) adv +
      (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
        encapsulationPublicOfSecret h).anonAdvantage
          (adv.cipherOf (scheme3Aux viewTag stealthAddress)) +
      (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
        (indCpaAdv
          (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
            encapsulationPublicOfSecret h) (scheme3Aux viewTag stealthAddress) adv false)).toReal := by
  exact unlinkAdvantage_ofKEMFull_le_indCpa _ _ adv

section LazyOracle

variable [DecidableEq ViewingPub] [DecidableEq EncapsulationKey] [DecidableEq EphemeralPub]
  [DecidableEq KemCiphertext] [DecidableEq EcdhSecret] [DecidableEq KemSecret]

/-- With one honest combiner call and no adversarial queries, a freshly sampled constant
combiner gives the same verdict distribution as the shared lazy random-oracle experiment.
This does not identify a constant function with a random oracle beyond this experiment. -/
theorem announcement_sampled_constant_eq_lazy :
    𝒟[(do
      let k ← ($ᵗ HybridSecret : ProbComp HybridSecret)
      (StealthScheme.scheme3
        (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
          encapsulationPublicOfSecret (fun _ => k)) viewTag stealthAddress).UnlinkExp adv)] =
    𝒟[Prod.fst <$> Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem
      viewTag stealthAddress
      (Scheme3ROSecurity.embed (EcdhSecret := EcdhSecret) (KemSecret := KemSecret)
        (HybridSecret := HybridSecret) adv) true] := by
  rw [Scheme3ROSecurity.experiment_embed_real_eq_ideal]
  simp only [StealthScheme.UnlinkExp, StealthScheme.unlinkSetup, StealthScheme.unlinkBranch,
    StealthScheme.scheme3, StealthScheme.ofKEMFull, scheme3HybridKEMROWith_eq,
    scheme3HybridKEMOfComponents, scheme3HybridKEM, KEM.parallel, scheme3Aux,
    Scheme3ROSecurity.experiment, Bool.false_eq_true, ↓reduceIte,
    Scheme3ROSecurity.runAdversary_embed, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply]
  rw [evalDist_bind_bind_swap ($ᵗ HybridSecret : ProbComp HybridSecret) spendingPubGen]
  refine evalDist_bind_congr' _ fun sp₀ => ?_
  rw [evalDist_bind_bind_swap ($ᵗ HybridSecret : ProbComp HybridSecret) ecdhKem.keygen]
  refine evalDist_bind_congr' _ fun e₀ => ?_
  rw [evalDist_bind_bind_swap ($ᵗ HybridSecret : ProbComp HybridSecret) mlkem.keygen]
  refine evalDist_bind_congr' _ fun p₀ => ?_
  rw [evalDist_bind_bind_swap ($ᵗ HybridSecret : ProbComp HybridSecret) spendingPubGen]
  refine evalDist_bind_congr' _ fun sp₁ => ?_
  rw [evalDist_bind_bind_swap ($ᵗ HybridSecret : ProbComp HybridSecret) ecdhKem.keygen]
  refine evalDist_bind_congr' _ fun e₁ => ?_
  rw [evalDist_bind_bind_swap ($ᵗ HybridSecret : ProbComp HybridSecret) mlkem.keygen]
  refine evalDist_bind_congr' _ fun p₁ => ?_
  rw [evalDist_bind_bind_swap ($ᵗ HybridSecret : ProbComp HybridSecret) ($ᵗ Bool : ProbComp Bool)]
  refine evalDist_bind_congr' _ fun b => ?_
  rw [evalDist_bind_bind_swap ($ᵗ HybridSecret : ProbComp HybridSecret) _]
  refine evalDist_bind_congr' _ fun ec => ?_
  rw [evalDist_bind_bind_swap ($ᵗ HybridSecret : ProbComp HybridSecret) _]

omit [DecidableEq ViewTag] [DecidableEq Address] in
/-- The shared-oracle real/ideal bound instantiated for the no-query announcement
adversary. The named component CPA reductions bound only the oracle hit event, not
ciphertext anonymity or complete announcement unlinkability. -/
theorem embedded_experiment_real_ideal_le_component_cpa
    [SampleableType EcdhSecret] [SampleableType KemSecret] :
    let a := Scheme3ROSecurity.embed (EcdhSecret := EcdhSecret) (KemSecret := KemSecret)
      (HybridSecret := HybridSecret) adv
    measureETVDist
      (Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress a true)
      (Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress a false) ≤
    min
      ((KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
          (Scheme3ROSecurity.ecdhHitReduction spendingPubGen ecdhKem mlkem
            viewTag stealthAddress a false) +
        KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
          (Scheme3ROSecurity.ecdhHitReduction spendingPubGen ecdhKem mlkem
            viewTag stealthAddress a true)) / 2)
      ((KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
          (Scheme3ROSecurity.mlkemHitReduction spendingPubGen ecdhKem mlkem
            viewTag stealthAddress a false) +
        KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
          (Scheme3ROSecurity.mlkemHitReduction spendingPubGen ecdhKem mlkem
            viewTag stealthAddress a true)) / 2) := by
  simpa only [Scheme3ROSecurity.ecdhHitBound, Scheme3ROSecurity.mlkemHitBound,
    Nat.cast_zero, ENNReal.div_eq_inv_mul, mul_zero, add_zero] using
    (Scheme3ROSecurity.experiment_real_ideal_tv_le_min spendingPubGen ecdhKem mlkem
      viewTag stealthAddress
      (Scheme3ROSecurity.embed (EcdhSecret := EcdhSecret) (KemSecret := KemSecret)
        (HybridSecret := HybridSecret) adv) 0 (Scheme3ROSecurity.embed_makes_no_queries adv))

/-- The honest combiner's lazy cache and the input recorded for the later hit test. -/
abbrev HonestState :=
  (KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext EcdhSecret
    KemSecret HybridSecret).QueryCache ×
  Option (Scheme3ROSecurity.CombIn (ViewingPub := ViewingPub)
    (EncapsulationKey := EncapsulationKey) (EphemeralPub := EphemeralPub)
    (KemCiphertext := KemCiphertext) (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))

/-- The honest oracle query samples via the lazy table and records its input. -/
noncomputable def honestOracle :
    QueryImpl (KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret)
      (StateT (HonestState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
        (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
        (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
        ProbComp) :=
  ⟨fun x => StateT.mk fun s => do
    let (answer, cache) ← ((KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub
      KemCiphertext EcdhSecret KemSecret HybridSecret).randomOracle x).run s.1
    pure (answer, (cache, some x))⟩

/-- Interpreter for honest sampling and the recording lazy combiner. -/
noncomputable def honestImpl :
    QueryImpl (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret)
      (StateT (HonestState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
        (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
        (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
        ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (HonestState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret)) ProbComp) +
    honestOracle (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret)

/-- Public randomness leaves the honest oracle state unchanged. -/
theorem honestImpl_lift {α : Type} (oa : ProbComp α)
    (s : HonestState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret)) :
    (simulateQ (honestImpl (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
      (liftM oa : OracleComp (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub
        KemCiphertext EcdhSecret KemSecret HybridSecret) α)).run s = (fun x => (x, s)) <$> oa := by
  unfold honestImpl
  rw [QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget,
    simulateQ_ofLift_eq_self, StateT.run_liftM, bind_pure_comp]

/-- The honest combiner invocation records its exact input while sampling the lazy cache. -/
theorem honestImpl_query
    (x : Scheme3ROSecurity.CombIn (ViewingPub := ViewingPub)
      (EncapsulationKey := EncapsulationKey) (EphemeralPub := EphemeralPub)
      (KemCiphertext := KemCiphertext) (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (s : HonestState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret)) :
    (simulateQ (honestImpl (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
      (KEM.combinerQuery (K := HybridSecret) (spec₂ := unifSpec) x)).run s =
      (do
        let (answer, cache) ← ((KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub
          KemCiphertext EcdhSecret KemSecret HybridSecret).randomOracle x).run s.1
        pure (answer, (cache, some x))) := by
  simp only [honestImpl, KEM.combinerQuery, simulateQ_query, OracleQuery.cont_query,
    OracleQuery.input_query, id_map, honestOracle]
  rfl

/-- Run actual `parallelRO` encapsulation and then the adaptive public-oracle adversary.
`none` records the impossible case that encapsulation made no combiner query. -/
noncomputable def oracleAnnouncementExperiment
    (oracleAdv : Scheme3ROSecurity.Adversary SpendingPub ViewingPub EncapsulationKey
      EphemeralPub KemCiphertext EcdhSecret KemSecret HybridSecret ViewTag Address) :
    ProbComp (Option (Bool × Bool)) := do
  let (m₀, m₁) ← Scheme3ROSecurity.recipientSetup spendingPubGen ecdhKem mlkem
  let b ← ($ᵗ Bool : ProbComp Bool)
  let m := if b then m₁ else m₀
  let (ck, state) ← (simulateQ (honestImpl (ViewingPub := ViewingPub)
    (EncapsulationKey := EncapsulationKey) (EphemeralPub := EphemeralPub)
    (KemCiphertext := KemCiphertext) (EcdhSecret := EcdhSecret) (KemSecret := KemSecret)
    (HybridSecret := HybridSecret))
    ((KEM.parallelRO (K := HybridSecret) ecdhKem mlkem viewingPublicOfSecret
      encapsulationPublicOfSecret).encaps (m.viewingPub, m.encapsulationKey))).run (∅, none)
  match state.2 with
  | none => pure none
  | some challenge =>
    let ann : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address :=
      (⟨ck.1.1, ck.1.2⟩, scheme3Aux viewTag stealthAddress ck.2 m)
    let (guess, finalState) ← Scheme3ROSecurity.runAdversary challenge oracleAdv m₀ m₁ ann
      (state.1, false)
    pure (some (b == guess, finalState.2))

omit [DecidableEq ViewTag] [DecidableEq Address] in
/-- The oracle-aware announcement game is exactly the existing real experiment, including
its cache, public oracle queries, and hit flag; the missing-record branch is unreachable. -/
theorem oracleAnnouncementExperiment_eq_real
    (oracleAdv : Scheme3ROSecurity.Adversary SpendingPub ViewingPub EncapsulationKey
      EphemeralPub KemCiphertext EcdhSecret KemSecret HybridSecret ViewTag Address) :
    oracleAnnouncementExperiment spendingPubGen ecdhKem mlkem viewingPublicOfSecret
      encapsulationPublicOfSecret viewTag stealthAddress oracleAdv =
      some <$> Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem viewTag
        stealthAddress oracleAdv true := by
  simp only [oracleAnnouncementExperiment, Scheme3ROSecurity.recipientSetup,
    Scheme3ROSecurity.experiment, KEM.parallelRO, KEM.parallelROOver, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, honestImpl_lift, honestImpl_query,
    bind_assoc, pure_bind, map_eq_bind_pure_comp,
    Function.comp_apply, scheme3Aux, ↓reduceIte]

omit [DecidableEq ViewTag] [DecidableEq Address] in
/-- The actual oracle-aware announcement game inherits the shared-oracle real/ideal
bound for any public combiner-query budget. The component bounds contain the named
recipient-specific CPA reductions and the `q / |K|` hit terms. -/
theorem oracleAnnouncementExperiment_real_ideal_le
    [SampleableType EcdhSecret] [SampleableType KemSecret]
    (oracleAdv : Scheme3ROSecurity.Adversary SpendingPub ViewingPub EncapsulationKey
      EphemeralPub KemCiphertext EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : Scheme3ROSecurity.MakesAtMostQueries oracleAdv q) :
    measureETVDist
      (oracleAnnouncementExperiment spendingPubGen ecdhKem mlkem viewingPublicOfSecret
        encapsulationPublicOfSecret viewTag stealthAddress oracleAdv)
      (some <$> Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem viewTag
        stealthAddress oracleAdv false) ≤
    min
      ((Scheme3ROSecurity.ecdhHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress
          oracleAdv q false +
        Scheme3ROSecurity.ecdhHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress
          oracleAdv q true) / 2)
      ((Scheme3ROSecurity.mlkemHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress
          oracleAdv q false +
        Scheme3ROSecurity.mlkemHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress
          oracleAdv q true) / 2) := by
  rw [oracleAnnouncementExperiment_eq_real]
  exact (measureETVDist_map_le _ _ (some : Bool × Bool → Option (Bool × Bool))
    Measurable.of_discrete).trans
    (Scheme3ROSecurity.experiment_real_ideal_tv_le_min spendingPubGen ecdhKem mlkem
      viewTag stealthAddress oracleAdv q hq)

end LazyOracle

end Scheme3ROSecurityJoin
end PqStealth

namespace PqStealth.Scheme3ROSecurityJoin

open MLKEM MLKEM.Concrete

/-- Fixed-function passive announcement bound at ML-KEM-1024. The hybrid IND-CPA,
auxiliary-key dependence, and ciphertext anonymity terms remain explicit residuals. -/
theorem announcement_unlinkAdvantage_le_indCpa_1024
    {SpendingPub ViewingPub ViewingSecret EphemeralPub EcdhSecret ViewTag Address : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (h : ViewingPub × EncapsulationKey mlkem1024 mlkem1024Encoding × EphemeralPub ×
      Ciphertext mlkem1024 mlkem1024Encoding × EcdhSecret × SharedSecret → SharedSecret)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub (EncapsulationKey mlkem1024 mlkem1024Encoding))
      (Scheme3Announcement EphemeralPub (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address)) :
    (StealthScheme.scheme3
      (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem1024KEM viewingPublicOfSecret
        encapsulationPublicOfSecret h) viewTag stealthAddress).unlinkAdvantage adv ≤
      (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
        (indCpaAdv
          (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem1024KEM viewingPublicOfSecret
            encapsulationPublicOfSecret h) (scheme3Aux viewTag stealthAddress) adv true)).toReal +
      auxKeyIndependence
        (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem1024KEM viewingPublicOfSecret
          encapsulationPublicOfSecret h) (scheme3Aux viewTag stealthAddress) adv +
      (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem1024KEM viewingPublicOfSecret
        encapsulationPublicOfSecret h).anonAdvantage
          (adv.cipherOf (scheme3Aux viewTag stealthAddress)) +
      (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
        (indCpaAdv
          (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem1024KEM viewingPublicOfSecret
            encapsulationPublicOfSecret h) (scheme3Aux viewTag stealthAddress) adv false)).toReal :=
  announcement_unlinkAdvantage_le_indCpa spendingPubGen ecdhKem mlkem1024KEM
    viewingPublicOfSecret encapsulationPublicOfSecret h viewTag stealthAddress adv

end PqStealth.Scheme3ROSecurityJoin
