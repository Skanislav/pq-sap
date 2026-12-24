import PqStealth.KEM.KEMAnonymity.StealthScheme
import PqStealth.MLKEM.SPRCCA
import PqStealth.Scheme.Scheme3

/-!
# Detection soundness

Scheme-3 detection soundness through named advantages (Xagawa, ePrint 2021/1323: the smoothness
game SSMT-CCA of Def. 2.9, used as in the proof of Theorem 3.2; Theorem 4.3 bounds SSMT-CCA for SXY
from strong disjoint-simulatability).

A false positive is a non-recipient's scan accepting an announcement made for another key pair.
`falsePositiveRate_ofKEMFull_le` bounds that rate, for any KEM-built scheme, by three terms:

* the SPR-CCA advantage of `fpSprReduction`, which makes the scanner the SPR-CCA adversary;
* the SSMT-CCA (smoothness) advantage of `fpSmtReduction`;
* `auxCollisionProb`, the probability that two independent uniform keys under two independent
  key pairs give equal auxiliary data.

`scheme3_falsePositiveRate_le` is the same bound at scheme 3's auxiliary data `scheme3Aux`. The
theorem takes the simulator as the parameter `sim`. For the ML-KEM-1024 hybrid of schemeId 3 the
intended simulator pairs a uniform point with `mlkem1024CompressedUniformCiphertext`. No term is
bounded here, for that hybrid or for the legacy ML-KEM-768 one.

## Main statements

* `PqStealth.scheme3_falsePositiveRate_le`: the false-positive rate of `StealthScheme.scheme3` is
  bounded by the three terms of `falsePositiveRate_ofKEMFull_le`

## References

* [Xag22]: the smoothness game SSMT-CCA (Def. 2.9), Theorem 3.2 and Theorem 4.3
-/

open OracleComp OracleSpec MeasureTheory ENNReal

namespace PqStealth

namespace KEM

section SSMTOracleGames

variable {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}

/-- Adversary for the smoothness game SSMT-CCA (Xagawa, ePrint 2021/1323, Def. 2.9). It has the
SPR-CCA shape, except that the post-challenge phase receives an `Option K`, so an explicit
rejection of the challenge is also a distinguishing input. -/
structure SSMT_CCA_Adversary (spec : OracleSpec ι) (PK C K : Type) where
  /-- State passed from the pre-challenge phase to the post-challenge phase. -/
  State : Type
  /-- Pre-challenge phase, given the challenge public key. -/
  preChallenge : PK → OracleComp (sprOracleSpec spec C K) State
  /-- Post-challenge phase, given the state, the challenge ciphertext, and its decapsulation
  (`none` on rejection). -/
  postChallenge : State → C → Option K → OracleComp (sprOracleSpec spec C K) Bool

/-- Smoothness game, real branch: the challenge ciphertext comes from `sim`, and the
post-challenge phase receives its decapsulation under the challenge secret key. -/
noncomputable def SSMT_CCA_Real (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C]
    [OracleSpec.AnswerMeasure spec] (sim : ProbComp C) (adv : SSMT_CCA_Adversary spec PK C K) :
    Measure Bool :=
  runtime.evalDist do
    let (pk, sk) ← kem.keygen
    let st ← simulateQ (sprPreChallengeImpl kem sk) (adv.preChallenge pk)
    let cStar ← runtime.liftProbComp sim
    let kStar ← kem.decaps sk cStar
    simulateQ (sprPostChallengeImpl kem sk cStar) (adv.postChallenge st cStar kStar)

/-- Smoothness game, ideal branch: the post-challenge phase receives a uniform key in place of
the decapsulation. -/
noncomputable def SSMT_CCA_Ideal (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C] [SampleableType K]
    [OracleSpec.AnswerMeasure spec] (sim : ProbComp C) (adv : SSMT_CCA_Adversary spec PK C K) :
    Measure Bool :=
  runtime.evalDist do
    let (pk, sk) ← kem.keygen
    let st ← simulateQ (sprPreChallengeImpl kem sk) (adv.preChallenge pk)
    let cStar ← runtime.liftProbComp sim
    let kStar ← runtime.liftProbComp ($ᵗ K)
    simulateQ (sprPostChallengeImpl kem sk cStar) (adv.postChallenge st cStar (some kStar))

/-- Smoothness advantage: the distinguishing advantage between the real and ideal branches. -/
noncomputable def SSMT_CCA_Advantage (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C] [SampleableType K]
    [OracleSpec.AnswerMeasure spec] (sim : ProbComp C) (adv : SSMT_CCA_Adversary spec PK C K) :
    ℝ :=
  (SSMT_CCA_Real kem runtime sim adv).boolDistAdvantage (SSMT_CCA_Ideal kem runtime sim adv)

end SSMTOracleGames

end KEM

variable {PK SK C K Aux : Type}

/-- SPR-CCA reduction for the false-positive experiment. The challenge key `pk₁` is the
recipient's. The pre-challenge phase draws the scanner's pair `(pk₀, sk₀)`; the post-challenge
phase decapsulates the challenge ciphertext under `sk₀` and accepts when the auxiliary data
agree. -/
def fpSprReduction [DecidableEq Aux] (kem : KEM PK SK C K) (auxGen : K → PK → Aux) :
    KEM.SPR_CCA_Adversary unifSpec PK C K where
  State := PK × SK × PK
  preChallenge pk₁ := do
    let (pk₀, sk₀) ← simulateQ (HasQuery.toQueryImpl (spec := unifSpec)
      (m := OracleComp (KEM.sprOracleSpec unifSpec C K))) kem.keygen
    pure (pk₁, sk₀, pk₀)
  postChallenge s cStar kStar := do
    let k? ← simulateQ (HasQuery.toQueryImpl (spec := unifSpec)
      (m := OracleComp (KEM.sprOracleSpec unifSpec C K))) (kem.decaps s.2.1 cStar)
    pure (k?.elim false fun k => decide (auxGen kStar s.1 = auxGen k s.2.2))

/-- SSMT-CCA reduction for the false-positive experiment. The challenge key is the scanner's
`pk₀`. The pre-challenge phase draws the recipient's `pk₁` and a uniform key `k₁`, which it
keeps in the state; the post-challenge phase compares `k₁` and `pk₁` against the decapsulated
key. -/
def fpSmtReduction [DecidableEq Aux] [SampleableType K] (kem : KEM PK SK C K)
    (auxGen : K → PK → Aux) : KEM.SSMT_CCA_Adversary unifSpec PK C K where
  State := PK × PK × K
  preChallenge pk₀ := do
    let (pk₁, _) ← simulateQ (HasQuery.toQueryImpl (spec := unifSpec)
      (m := OracleComp (KEM.sprOracleSpec unifSpec C K))) kem.keygen
    let k₁ ← simulateQ (HasQuery.toQueryImpl (spec := unifSpec)
      (m := OracleComp (KEM.sprOracleSpec unifSpec C K))) ($ᵗ K)
    pure (pk₀, pk₁, k₁)
  postChallenge s _ k? :=
    pure (k?.elim false fun k => decide (auxGen s.2.2 s.2.1 = auxGen k s.1))

/-- The collision experiment: two independent key pairs and two independent uniform keys, with
the event that the auxiliary data of the two (key, public key) pairs agree. -/
def auxCollisionExp [DecidableEq Aux] [SampleableType K] (kem : KEM PK SK C K)
    (auxGen : K → PK → Aux) : ProbComp Bool := do
  let (pk₀, _) ← kem.keygen
  let (pk₁, _) ← kem.keygen
  let k₀ ← $ᵗ K
  let k₁ ← $ᵗ K
  pure (decide (auxGen k₁ pk₁ = auxGen k₀ pk₀))

/-- Probability that `auxCollisionExp` accepts: the aux-collision term of the false-positive
bound. -/
noncomputable def auxCollisionProb [DecidableEq Aux] [SampleableType K] (kem : KEM PK SK C K)
    (auxGen : K → PK → Aux) : ℝ :=
  (Pr{let x ← auxCollisionExp kem auxGen}[x = true]).toReal

/-- The `Pr` probability of `true` for a `ProbComp Bool` is the `{true}` mass of its
distribution. -/
theorem prEvent_true_toReal_eq_evalDist (mx : ProbComp Bool) :
    (Pr{let x ← mx}[x = true]).toReal = (𝒟[mx] {true}).toReal := by
  rw [prEvent_eq_evalDist_singleton]

/-- A uniform draw independent of the outer draw commutes past a later key-independent draw. -/
theorem evalDist_uniform_past_draw {α β K' γ : Type} [MeasurableSpace γ] (mz : ProbComp α)
    (u : ProbComp K') (my : ProbComp β) (G : α → K' → β → ProbComp γ) :
    𝒟[mz >>= fun z => u >>= fun k => my >>= fun y => G z k y] =
      𝒟[mz >>= fun z => my >>= fun y => u >>= fun k => G z k y] :=
  OracleComp.evalDist_bind_congr_of_support mz _ _ fun z _ =>
    OracleComp.evalDist_bind_bind_swap u my fun k y => G z k y

/-- An unobserved draw in front of a continuation leaves the measure unchanged. -/
theorem evalDist_drop_draw_bind {C' K' γ : Type} [MeasurableSpace γ] (u : ProbComp K')
    (sim : ProbComp C') (M : K' → ProbComp γ) :
    𝒟[u >>= fun k => sim >>= fun _ => M k] = 𝒟[u >>= M] :=
  OracleComp.evalDist_bind_congr_of_support u _ _ fun k _ =>
    OracleComp.evalDist_bind_const sim (M k)

/-- The false-positive experiment is the SPR-CCA real experiment of `fpSprReduction`. The
experiment draws the scanner's key pair first and the recipient's second; the SPR-CCA game draws
the recipient's first, and `KEM.evalDist_keygen_swap` reorders them. -/
theorem falsePositiveExp_evalDist_eq_sprReal [DecidableEq C] [DecidableEq Aux]
    (kem : KEM PK SK C K) (auxGen : K → PK → Aux) :
    𝒟[(StealthScheme.ofKEMFull kem auxGen).FalsePositiveExp] =
      KEM.SPR_CCA_Real kem ProbCompRuntime.probComp (fpSprReduction kem auxGen) := by
  unfold StealthScheme.FalsePositiveExp StealthScheme.ofKEMFull KEM.SPR_CCA_Real
    fpSprReduction
  simp only [ProbCompRuntime.probComp_evalDist, bind_assoc, pure_bind, simulateQ_bind,
    simulateQ_pure, KEM.simulateQ_sprPre_lift, KEM.simulateQ_sprPost_lift]
  conv_lhs => rw [KEM.evalDist_keygen_swap kem]

/-- The SPR-CCA ideal experiment of `fpSprReduction` is the SSMT-CCA real experiment of
`fpSmtReduction`: the uniform key and the scanner's and recipient's key pairs are reordered so
that the roles of the two key pairs match. -/
theorem sprIdeal_eq_ssmtReal [DecidableEq C] [DecidableEq Aux] [SampleableType K]
    (kem : KEM PK SK C K) (auxGen : K → PK → Aux) (sim : ProbComp C) :
    KEM.SPR_CCA_Ideal kem ProbCompRuntime.probComp sim (fpSprReduction kem auxGen) =
      KEM.SSMT_CCA_Real kem ProbCompRuntime.probComp sim (fpSmtReduction kem auxGen) := by
  unfold KEM.SPR_CCA_Ideal KEM.SSMT_CCA_Real fpSprReduction fpSmtReduction
  simp only [ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_liftProbComp,
    bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, KEM.simulateQ_sprPre_lift,
    KEM.simulateQ_sprPost_lift]
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ K) kem.keygen]
  rw [evalDist_uniform_past_draw kem.keygen ($ᵗ K) kem.keygen]
  conv_lhs => rw [KEM.evalDist_keygen_swap kem]

/-- The SSMT-CCA ideal experiment of `fpSmtReduction` is the collision experiment: the
simulator's draw is unobserved, and the two uniform keys commute. -/
theorem ssmtIdeal_eq_auxCollisionExp [DecidableEq C] [DecidableEq Aux] [SampleableType K]
    (kem : KEM PK SK C K) (auxGen : K → PK → Aux) (sim : ProbComp C) :
    KEM.SSMT_CCA_Ideal kem ProbCompRuntime.probComp sim (fpSmtReduction kem auxGen) =
      𝒟[auxCollisionExp kem auxGen] := by
  unfold KEM.SSMT_CCA_Ideal fpSmtReduction auxCollisionExp
  simp only [ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_liftProbComp,
    bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, KEM.simulateQ_sprPre_lift, Option.elim]
  refine OracleComp.evalDist_bind_congr_of_support kem.keygen _ _ fun X _ => ?_
  refine OracleComp.evalDist_bind_congr_of_support kem.keygen _ _ fun Y _ => ?_
  rw [evalDist_drop_draw_bind]
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ K) ($ᵗ K)]

/-- **Detection soundness for KEM-built schemes.** The false-positive rate of the scheme built
from a KEM and auxiliary data is at most the SPR-CCA advantage of `fpSprReduction`, plus the
SSMT-CCA advantage of `fpSmtReduction`, plus the aux-collision probability. -/
theorem falsePositiveRate_ofKEMFull_le [DecidableEq C] [DecidableEq Aux] [SampleableType K]
    (kem : KEM PK SK C K) (auxGen : K → PK → Aux) (sim : ProbComp C) :
    (StealthScheme.ofKEMFull kem auxGen).falsePositiveRate ≤
      KEM.SPR_CCA_Advantage kem ProbCompRuntime.probComp sim (fpSprReduction kem auxGen) +
        KEM.SSMT_CCA_Advantage kem ProbCompRuntime.probComp sim (fpSmtReduction kem auxGen) +
        auxCollisionProb kem auxGen := by
  have hSprReal : IsFiniteMeasure
      (KEM.SPR_CCA_Real kem ProbCompRuntime.probComp (fpSprReduction kem auxGen)) := by
    unfold KEM.SPR_CCA_Real
    infer_instance
  have hSprIdeal : IsFiniteMeasure
      (KEM.SPR_CCA_Ideal kem ProbCompRuntime.probComp sim (fpSprReduction kem auxGen)) := by
    unfold KEM.SPR_CCA_Ideal
    infer_instance
  have hSsmtReal : IsFiniteMeasure
      (KEM.SSMT_CCA_Real kem ProbCompRuntime.probComp sim (fpSmtReduction kem auxGen)) := by
    unfold KEM.SSMT_CCA_Real
    infer_instance
  have hSsmtIdeal : IsFiniteMeasure
      (KEM.SSMT_CCA_Ideal kem ProbCompRuntime.probComp sim (fpSmtReduction kem auxGen)) := by
    unfold KEM.SSMT_CCA_Ideal
    infer_instance
  have hFP : (StealthScheme.ofKEMFull kem auxGen).falsePositiveRate =
      (KEM.SPR_CCA_Real kem ProbCompRuntime.probComp (fpSprReduction kem auxGen)
        {true}).toReal := by
    unfold StealthScheme.falsePositiveRate
    rw [prEvent_true_toReal_eq_evalDist, falsePositiveExp_evalDist_eq_sprReal]
  have hSpr : (KEM.SPR_CCA_Ideal kem ProbCompRuntime.probComp sim
        (fpSprReduction kem auxGen) {true}).toReal =
      (KEM.SSMT_CCA_Real kem ProbCompRuntime.probComp sim
        (fpSmtReduction kem auxGen) {true}).toReal := by
    rw [sprIdeal_eq_ssmtReal]
  have hAux : auxCollisionProb kem auxGen =
      (KEM.SSMT_CCA_Ideal kem ProbCompRuntime.probComp sim
        (fpSmtReduction kem auxGen) {true}).toReal := by
    unfold auxCollisionProb
    rw [prEvent_true_toReal_eq_evalDist, ssmtIdeal_eq_auxCollisionExp]
  have hA : (KEM.SPR_CCA_Real kem ProbCompRuntime.probComp (fpSprReduction kem auxGen)
        {true}).toReal ≤
      (KEM.SPR_CCA_Ideal kem ProbCompRuntime.probComp sim
        (fpSprReduction kem auxGen) {true}).toReal +
        KEM.SPR_CCA_Advantage kem ProbCompRuntime.probComp sim (fpSprReduction kem auxGen) :=
    MeasureTheory.Measure.apply_true_toReal_le_add_boolDistAdvantage
  have hC : (KEM.SSMT_CCA_Real kem ProbCompRuntime.probComp sim
        (fpSmtReduction kem auxGen) {true}).toReal ≤
      (KEM.SSMT_CCA_Ideal kem ProbCompRuntime.probComp sim
        (fpSmtReduction kem auxGen) {true}).toReal +
        KEM.SSMT_CCA_Advantage kem ProbCompRuntime.probComp sim (fpSmtReduction kem auxGen) :=
    MeasureTheory.Measure.apply_true_toReal_le_add_boolDistAdvantage
  linarith

/-- **Detection soundness for scheme 3.** The false-positive rate of `StealthScheme.scheme3` is
bounded by the three terms of `falsePositiveRate_ofKEMFull_le`, at the auxiliary data
`scheme3Aux viewTag stealthAddress`. For the ML-KEM-1024 hybrid of schemeId 3 the intended
simulator pairs a uniform point with `mlkem1024CompressedUniformCiphertext`. `sim` is a parameter,
so the bound holds for any simulator, and the choice matters only for the named advantages, none
of which is bounded here. -/
theorem scheme3_falsePositiveRate_le {SpendingPub ViewingPub EncapsulationKey ViewingSecret
      DecapsulationKey EphemeralPub KemCiphertext HybridSecret ViewTag Address : Type}
    [DecidableEq (Scheme3Ciphertext EphemeralPub KemCiphertext)] [DecidableEq ViewTag]
    [DecidableEq Address] [SampleableType HybridSecret]
    (hybridKem : KEM (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext) HybridSecret)
    (viewTag : HybridSecret → ViewTag) (stealthAddress : SpendingPub → HybridSecret → Address)
    (sim : ProbComp (Scheme3Ciphertext EphemeralPub KemCiphertext)) :
    (StealthScheme.scheme3 hybridKem viewTag stealthAddress).falsePositiveRate ≤
      KEM.SPR_CCA_Advantage hybridKem ProbCompRuntime.probComp sim
          (fpSprReduction hybridKem (scheme3Aux viewTag stealthAddress)) +
        KEM.SSMT_CCA_Advantage hybridKem ProbCompRuntime.probComp sim
          (fpSmtReduction hybridKem (scheme3Aux viewTag stealthAddress)) +
        auxCollisionProb hybridKem (scheme3Aux viewTag stealthAddress) :=
  falsePositiveRate_ofKEMFull_le hybridKem (scheme3Aux viewTag stealthAddress) sim

end PqStealth
