import PqStealth.Erc8441.Scheme3ROM
import PqStealth.Erc8441.Secp256k1Sec2
import VCVio.OracleComp.Constructions.SampleableType.ZMod

/-!
# ROM unlinkability of scheme 3

`erc8441_scheme3_rom_unlinkAdvantage_le` bounds the unlinkability advantage of the ROM scheme-3
game `romUnlinkExp` (any fuel) by the ML-KEM-1024 SPR bounds of a named ciphertext-only reduction
(`romReducedAdv`, built from `romCipherAdv`), the ML-KEM-1024 IND-CPA advantages of the named
combiner-hit reductions `romOwReduction true/false`, two query-budget terms `qC / 2^256` and
`qA / 2^256` per branch, and `6 * offsetBadRate`.

Per branch of the hidden bit the game is moved, hop by hop, to a game that depends on the branch
only through the ciphertext `(epk, ct)`:

* **R** (`boolDistAdvantage_romUnlink_fuel_le`): the fuel-truncated sender agrees with the
  one-attempt sender (offset `0` on an invalid digest) when the first digest is valid. The first
  digest is a fresh oracle answer, so it is invalid with probability exactly `offsetBadRate`
  (`prEvent_romAttempt_offsetBad`). Cost `offsetBadRate`.
* **H1** (`boolDistAdvantage_romH1_le`): the sender's combiner answer is replaced by a fresh
  uniform value. The runs agree until the challenge combiner input is cached in the reprogrammed
  run (`prEvent_romRun_query_fst_le`). That event is the success event of `romOwReduction b`
  with the real ML-KEM key (`prEvent_romH1Hit_eq_indCpaReal`); with a random key it has
  probability at most `qC / 2^256` (`prEvent_indCpaRand_le`). Cost
  `IND_CPA_Advantage (romOwReduction b) + qC / 2^256`.
* **H2** (`boolDistAdvantage_romH2_le`): the tag/offset answer at the now-unused fresh shared
  secret is replaced by a fresh uniform pair; the runs agree until the adversary queries that
  shared secret (`prEvent_romH2Hit_le`). Cost `qA / 2^256`.
* **H3** (`measureETVDist_romH2Branch_le`): the offset of a uniform digest is replaced by a
  uniform scalar: the digest cast agrees with the offset except on digests `≥ n`, and the cast of a
  uniform 256-bit value is within the exact `SampleableType.measureETVDist_natCast_uniformSample_zmod`
  distance of uniform. Cost `2 * offsetBadRate`.
* **H4** (`romH3Branch_evalDistEq_romH4Branch`): with an honest spending key `s • G`, the stealth
  point `s • G + x • G` of a uniform `x` is the point of the uniform scalar `s + x`, so the
  spending key drops out.
* **H5** (`romH4Branch_eq_anonBranch`): what remains is the scheme-3 hybrid's anonymity game for
  the named ciphertext-only adversary `romCipherAdv`, which simulates the address oracle itself;
  `anonAdvantage_parallel_mlkem1024_le_mlwe` bounds it by the two ML-KEM-1024 SPR bounds.

The coefficient of `offsetBadRate` is `6`: H3 is charged through the
cast of the digest, which costs `offsetBadRate` twice per branch.

## Main definitions

* `PqStealth.Erc8441.romOwReduction`: the combiner-hit reduction: it places the ML-KEM challenge
  key as recipient `b`'s encapsulation key.
* `PqStealth.Erc8441.romReducedAdv`: the ML-KEM-1024 reduction adversary of the random-oracle
  capstone.

## Main statements

* `PqStealth.Erc8441.erc8441_scheme3_rom_unlinkAdvantage_le`: the random-oracle unlinkability
  bound for ERC-8441 scheme 3; the ML-KEM-1024 terms stay open.
* `PqStealth.Erc8441.erc8441_scheme3_rom_hypotheses_inhabited`: the capstone's hypotheses are
  simultaneously satisfiable.
* `PqStealth.Erc8441.erc8441_scheme3_rom_unlinkAdvantage_le_sec2`: the random-oracle
  unlinkability bound with the SEC 2 facts discharged.
* `PqStealth.Erc8441.prEvent_romAttempt_offsetBad`: the first offset digest of the sender is
  unusable with probability exactly `offsetBadRate`.
* `PqStealth.Erc8441.prEvent_romG1Exp_le`: hop H2: a uniform tag/offset answer changes each
  outcome by at most the `romH2HitExp` probability.
* `PqStealth.Erc8441.measureETVDist_romG2Exp_le`: hop H3: the offset of a uniform digest is
  within `2 * offsetBadRate` of a uniform scalar.
* `PqStealth.Erc8441.romG3Exp_evalDistEq_romG4Exp`: hop H4: with honest spending keys, `romG3Exp`
  and `romG4Exp` have the same distribution.
* `PqStealth.Erc8441.prEvent_romH1HitExp_le`: the cost of hop H1 is at most the IND-CPA advantage
  of `romOwReduction` plus `qC / 2 ^ 256`.
-/

open OracleComp OracleSpec MLKEM MLKEM.Concrete MeasureTheory
open scoped ENNReal

namespace PqStealth.Erc8441

/-! ## Query predicates and the size of the shared-secret space -/

/-- Whether a query of the ROM world is a combiner query. -/
def isRomCombQuery : RomWorld.Domain → Bool
  | .inr (.inl (.inl _)) => true
  | _ => false

/-- Whether a query of the ROM world is a view-tag/offset-digest query. -/
def isRomAuxQuery : RomWorld.Domain → Bool
  | .inr (.inl (.inr _)) => true
  | _ => false

theorem card_sharedSecret : Fintype.card SharedSecret = 2 ^ 256 := by
  have h8 : Fintype.card UInt8 = 2 ^ 8 :=
    (Fintype.card_congr FinEnum.equiv).trans (Fintype.card_fin _)
  rw [show Fintype.card SharedSecret = Fintype.card (Vector UInt8 32) from rfl,
    Fintype.card_arrayVector, h8, ← pow_mul]

/-- An injective image of a uniform shared secret hits a fixed point with probability at most
`2^-256`. -/
theorem prEvent_sharedSecret_injective_le {T : Type} (g : SharedSecret → T)
    (hg : Function.Injective g) (t : T) :
    Pr{let u ← $ᵗ SharedSecret}[g u = t] ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have h := prEvent_uniform_injective_eq_le g hg t
  rwa [card_sharedSecret, Nat.cast_pow, Nat.cast_ofNat] at h

theorem offsetBadRate_nonneg : 0 ≤ offsetBadRate := by
  unfold offsetBadRate
  positivity

theorem ofReal_offsetBadRate :
    ENNReal.ofReal offsetBadRate =
      ((2 ^ 256 - Secp256k1.n + 1 : Nat) : ℝ≥0∞) / 2 ^ 256 := by
  unfold offsetBadRate
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- A uniform digest is unusable with probability `offsetBadRate`, as an extended real. -/
theorem prEvent_uniform_offsetBad_eq :
    Pr{let d ← $ᵗ (Fin (2 ^ 256))}[offsetBad d.val = true] = ENNReal.ofReal offsetBadRate := by
  rw [← prEvent_uniform_offsetBad, ENNReal.ofReal_toReal (prEvent_ne_top _)]

/-- The digest half of a uniform tag/digest pair is unusable with probability `offsetBadRate`. -/
theorem prEvent_uniform_pair_offsetBad :
    Pr{let td ← ($ᵗ (Fin 256 × Fin (2 ^ 256)))}[offsetOfDigest td.2 = none] =
      ENNReal.ofReal offsetBadRate := by
  have hn1 : 1 ≤ Secp256k1.n := by decide
  have hnN : Secp256k1.n ≤ 2 ^ 256 := by decide +kernel
  have hfilter : (Finset.univ.filter fun td : Fin 256 × Fin (2 ^ 256) =>
      offsetOfDigest td.2 = none) = Finset.univ ×ˢ (Finset.univ.filter fun t : Fin (2 ^ 256) =>
        (!decide (0 < t.val ∧ t.val < Secp256k1.n)) = true) := by
    ext td
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      offsetOfDigest_eq_none_iff, offsetBad]
  rw [SampleableType.prEvent_uniformSample, hfilter, Finset.card_product,
    card_bad_fin (2 ^ 256) Secp256k1.n hn1 hnN, ofReal_offsetBadRate]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)

/-! ## Generic glue -/

/-- A dead draw does not change the output distribution. -/
theorem evalDistEq_bind_const {α β : Type} (mx : ProbComp α) (my : ProbComp β) :
    (mx >>= fun _ => my) =ᵈ my := by
  let _ : MeasurableSpace β := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const mx my)

/-- Total variation bounds after a common prefix give a distinguishing-advantage bound. -/
theorem boolDistAdvantage_bind_le_of_measureETVDist_le {α : Type} (pre : ProbComp α)
    (f g : α → ProbComp Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a ∈ support pre, measureETVDist (f a) (g a) ≤ ENNReal.ofReal ε) :
    (pre >>= f).boolDistAdvantage (pre >>= g) ≤ ε := by
  let _ : MeasurableSpace α := ⊤
  have hETV : measureETVDist (pre >>= f) (pre >>= g) ≤ ENNReal.ofReal ε := by
    refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
      Measurable.of_discrete (fun _ => ENNReal.ofReal ε)
      (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete h)).trans ?_
    simp only [lintegral_const, measure_univ, mul_one, le_refl]
  refine (boolDistAdvantage_le_measureTVDist _ _).trans ?_
  rw [measureTVDist_eq_toReal_measureETVDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hETV).trans_eq (ENNReal.toReal_ofReal hε)

/-- The probability of `true` moves by at most the distinguishing advantage. -/
theorem prEvent_true_toReal_le_add_boolDist (p q : ProbComp Bool) :
    (Pr{let z ← p}[z = true]).toReal ≤
      (Pr{let z ← q}[z = true]).toReal + p.boolDistAdvantage q := by
  unfold PFunctor.FreeM.boolDistAdvantage
  rw [Measure.toReal_boolDist, ← prEvent_eq_evalDist_singleton p true,
    ← prEvent_eq_evalDist_singleton q true]
  linarith [le_abs_self ((Pr{let z ← p}[z = true]).toReal - (Pr{let z ← q}[z = true]).toReal)]

/-- The branch of the KEM IND-CPA game selected by the challenge bit: encapsulate to the
challenge key, then give the adversary the real key (`true`) or a uniform one (`false`). -/
noncomputable def indCpaBranch {PK SK C K : Type} [SampleableType K] (kem : KEM PK SK C K)
    (A : kem.IND_CPA_Adversary) (b : Bool) (a : PK × A.State) : ProbComp Bool := do
  let ck ← kem.encaps a.1
  let kRand ← ($ᵗ K)
  A.postChallenge a.2 ck.1 (if b then ck.2 else kRand)

/-- A KEM IND-CPA advantage is the distinguishing advantage between the real-key and the
random-key experiments. -/
theorem indCpaAdvantage_toReal_eq {PK SK C K : Type} [SampleableType K] (kem : KEM PK SK C K)
    (A : kem.IND_CPA_Adversary) :
    (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp A).toReal =
      (KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp A true).boolDistAdvantage
        (KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp A false) := by
  have hgame : KEMScheme.IND_CPA_Game ProbCompRuntime.probComp A =
      (do
        let a ← (kem.keygen >>= fun ks => A.preChallenge ks.1 >>= fun st => pure (ks.1, st))
        let b ← ($ᵗ Bool)
        let z ← indCpaBranch kem A b a
        pure (b == z)) := by
    simp only [KEMScheme.IND_CPA_Game, indCpaBranch, bind_assoc, pure_bind,
      ProbCompRuntime.probComp_liftProbComp]
  have hexp : ∀ b, KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp A b =
      (kem.keygen >>= fun ks => A.preChallenge ks.1 >>= fun st => pure (ks.1, st)) >>=
        indCpaBranch kem A b := by
    intro b
    simp only [KEMScheme.IND_CPA_Experiment, indCpaBranch, bind_assoc, pure_bind,
      ProbCompRuntime.probComp_liftProbComp]
  rw [KEMScheme.IND_CPA_Advantage_eq_game_bias, ProbCompRuntime.probComp_evalDist, hgame,
    hexp, hexp]
  exact ProbComp.boolBiasAdvantage_bind_uniformBool_branch _ _

/-! ## The game hops -/

section Hops

variable (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)

/-- The sender's continuation at fuel `0` after the tag/offset answer: publish at the total
offset of the digest and run the adversary. -/
noncomputable def romTail (adv : ROMUnlinkAdv) (m0 m1 m : RomMetaAddr) (c : RomCiphertext)
    (td : Fin 256 × Fin (2 ^ 256)) : OracleComp RomWorld Bool :=
  romFinish hp hord m c td.1 (offsetOfDigestTotal td.2) >>= adv m0 m1

/-- Normal form of the one-attempt branch: both encapsulations are sampled up front, then the
combiner query, the tag/offset query and the publication run against the fresh oracle. -/
theorem romUnlinkBranch_zero_eq (adv : ROMUnlinkAdv) (b : Bool)
    (a : RomMetaAddr × RomMetaAddr) :
    romUnlinkBranch hp hord hn 0 adv b a =
      (secp256k1KEM hp hord hn xCoordBytes).encaps (if b then a.2 else a.1).viewingPub >>=
        fun ck₁ =>
      PqStealth.mlkem1024KEM.encaps (if b then a.2 else a.1).encapsulationKey >>= fun ck₂ =>
      Prod.fst <$> (simulateQ romHashSpec.romImpl
        (romCombQ (romCombInOf (if b then a.2 else a.1) ck₁ ck₂) >>= fun ss => romAuxQ ss >>=
          romTail hp hord adv a.1 a.2 (if b then a.2 else a.1)
            { ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 })).run ∅ := by
  unfold romUnlinkBranch romTail
  rw [StateT.run'_eq, romAnnounce_zero]
  unfold romAttempt
  simp only [bind_assoc, pure_bind]
  rw [romRun_liftM_bind, map_bind]
  refine bind_congr fun ck₁ => ?_
  rw [romRun_liftM_bind, map_bind]

/-- One sender attempt from the empty cache: both encapsulations, then a fresh uniform shared
secret and a fresh uniform tag/digest pair. -/
theorem romRun_romAttempt (m : RomMetaAddr) :
    (simulateQ romHashSpec.romImpl (romAttempt hp hord hn m)).run ∅ =
      (secp256k1KEM hp hord hn xCoordBytes).encaps m.viewingPub >>= fun ck₁ =>
      PqStealth.mlkem1024KEM.encaps m.encapsulationKey >>= fun ck₂ =>
      ($ᵗ SharedSecret) >>= fun ss => ($ᵗ (Fin 256 × Fin (2 ^ 256))) >>= fun td =>
      pure (({ ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 }, td),
        ((∅ : romHashSpec.QueryCache).cacheQuery (.inl (.inl (romCombInOf m ck₁ ck₂)))
          ss).cacheQuery (.inl (.inr ss)) td) := by
  unfold romAttempt
  rw [romRun_liftM_bind]
  refine bind_congr fun ck₁ => ?_
  rw [romRun_liftM_bind]
  refine bind_congr fun ck₂ => ?_
  unfold romCombQ romAuxQ
  rw [romRun_query_bind_of_none _ _ (QueryCache.empty_apply _)]
  refine bind_congr fun ss => ?_
  rw [romRun_query_bind_of_none _ _ (by
    rw [QueryCache.cacheQuery_of_ne _ _ (Sum.inl_injective.ne Sum.inr_ne_inl),
      QueryCache.empty_apply])]
  refine bind_congr fun td => ?_
  rw [simulateQ_pure, StateT.run_pure]

/-- The first offset digest of the sender is a fresh oracle answer, so it is unusable with
probability exactly `offsetBadRate`. -/
theorem prEvent_romAttempt_offsetBad (m : RomMetaAddr) :
    Pr{let y ← (simulateQ romHashSpec.romImpl (romAttempt hp hord hn m)).run ∅}[
      offsetOfDigest y.1.2.2 = none] = ENNReal.ofReal offsetBadRate := by
  rw [romRun_romAttempt]
  refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun ck₁ => ?_
  refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun ck₂ => ?_
  refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun ss => ?_
  rw [bind_pure_comp, prEvent_map]
  exact prEvent_uniform_pair_offsetBad


/-! ## Hop R: the retrying sender -/

/-- Two runs of the lazy random oracle with a common prefix whose continuations coincide off a
bad set of prefix outputs are within the probability that the prefix output is bad. -/
private theorem measureETVDist_romRun'_bind_le_prEvent {α : Type}
    (pre : OracleComp RomWorld α) (f g : α → OracleComp RomWorld Bool) (bad : α → Prop)
    (h : ∀ x, ¬ bad x → f x = g x) :
    measureETVDist ((simulateQ romHashSpec.romImpl (pre >>= f)).run' ∅)
        ((simulateQ romHashSpec.romImpl (pre >>= g)).run' ∅) ≤
      Pr{let y ← (simulateQ romHashSpec.romImpl pre).run ∅}[bad y.1] := by
  rw [StateT.run'_eq, StateT.run'_eq, simulateQ_bind, simulateQ_bind, StateT.run_bind,
    StateT.run_bind, map_bind, map_bind]
  refine measureETVDist_bind_left_le_prEvent_of_evalDistEq _ _ _
    (fun y : α × romHashSpec.QueryCache => bad y.1) fun y hy => ?_
  rw [h y.1 hy]

/-- **Hop R, one branch.** The fuel-truncated sender is within `offsetBadRate` of the
one-attempt sender: the two agree unless the first attempt's offset digest is unusable, and that
digest is a fresh oracle answer. -/
theorem measureETVDist_romUnlinkBranch_le (fuel : Nat) (adv : ROMUnlinkAdv) (b : Bool)
    (a : RomMetaAddr × RomMetaAddr) :
    measureETVDist (romUnlinkBranch hp hord hn fuel adv b a)
      (romUnlinkBranch hp hord hn 0 adv b a) ≤ ENNReal.ofReal offsetBadRate := by
  cases fuel with
  | zero =>
    rw [measureETVDist_self]
    exact zero_le
  | succ n =>
    unfold romUnlinkBranch
    rw [romAnnounce_succ, romAnnounce_zero, bind_assoc, bind_assoc]
    refine (measureETVDist_romRun'_bind_le_prEvent _ _ _
      (fun r : RomCiphertext × (Fin 256 × Fin (2 ^ 256)) => offsetOfDigest r.2.2 = none)
      fun r hr => ?_).trans (prEvent_romAttempt_offsetBad hp hord hn _).le
    obtain ⟨off, hoff⟩ := Option.ne_none_iff_exists'.1 hr
    simp only [offsetOfDigestTotal, hoff, Option.elim_some, Option.getD_some]

/-! ## The intermediate games -/

/-- **G1.** The sender's combiner answer is an independent uniform shared secret, and the
combiner is left unprogrammed at the challenge input. -/
noncomputable def romH1Branch (adv : ROMUnlinkAdv) (b : Bool) (a : RomMetaAddr × RomMetaAddr) :
    ProbComp Bool :=
  (secp256k1KEM hp hord hn xCoordBytes).encaps (if b then a.2 else a.1).viewingPub >>= fun ck₁ =>
  PqStealth.mlkem1024KEM.encaps (if b then a.2 else a.1).encapsulationKey >>= fun ck₂ =>
  ($ᵗ SharedSecret) >>= fun ss =>
  Prod.fst <$> (simulateQ romHashSpec.romImpl (romAuxQ ss >>=
    romTail hp hord adv a.1 a.2 (if b then a.2 else a.1)
      { ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 })).run ∅

/-- The event that `G1` ends with the challenge combiner input cached: the cost of hop H1. -/
noncomputable def romH1Hit (adv : ROMUnlinkAdv) (b : Bool) (a : RomMetaAddr × RomMetaAddr) :
    ProbComp Bool :=
  (secp256k1KEM hp hord hn xCoordBytes).encaps (if b then a.2 else a.1).viewingPub >>= fun ck₁ =>
  PqStealth.mlkem1024KEM.encaps (if b then a.2 else a.1).encapsulationKey >>= fun ck₂ =>
  ($ᵗ SharedSecret) >>= fun ss =>
  (fun w => (w.2 (.inl (.inl (romCombInOf (if b then a.2 else a.1) ck₁ ck₂)))).isSome) <$>
    (simulateQ romHashSpec.romImpl (romAuxQ ss >>=
      romTail hp hord adv a.1 a.2 (if b then a.2 else a.1)
        { ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 })).run ∅

/-- **G2.** The view tag and offset digest are an independent uniform pair, and the aux oracle is
left unprogrammed at the fresh shared secret. -/
noncomputable def romH2Branch (adv : ROMUnlinkAdv) (b : Bool) (a : RomMetaAddr × RomMetaAddr) :
    ProbComp Bool :=
  (secp256k1KEM hp hord hn xCoordBytes).encaps (if b then a.2 else a.1).viewingPub >>= fun ck₁ =>
  PqStealth.mlkem1024KEM.encaps (if b then a.2 else a.1).encapsulationKey >>= fun ck₂ =>
  ($ᵗ (Fin 256 × Fin (2 ^ 256))) >>= fun td =>
  Prod.fst <$> (simulateQ romHashSpec.romImpl
    (romTail hp hord adv a.1 a.2 (if b then a.2 else a.1)
      { ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 } td)).run ∅

/-- The event that `G2` ends with the fresh shared secret cached at the aux oracle: the cost of
hop H2. -/
noncomputable def romH2Hit (adv : ROMUnlinkAdv) (b : Bool) (a : RomMetaAddr × RomMetaAddr) :
    ProbComp Bool :=
  (secp256k1KEM hp hord hn xCoordBytes).encaps (if b then a.2 else a.1).viewingPub >>= fun ck₁ =>
  PqStealth.mlkem1024KEM.encaps (if b then a.2 else a.1).encapsulationKey >>= fun ck₂ =>
  ($ᵗ SharedSecret) >>= fun ss =>
  ($ᵗ (Fin 256 × Fin (2 ^ 256))) >>= fun td =>
  (fun w => (w.2 (.inl (.inr ss))).isSome) <$>
    (simulateQ romHashSpec.romImpl
      (romTail hp hord adv a.1 a.2 (if b then a.2 else a.1)
        { ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 } td)).run ∅

/-- **G3.** The published offset is an independent uniform scalar. -/
noncomputable def romH3Branch (adv : ROMUnlinkAdv) (b : Bool) (a : RomMetaAddr × RomMetaAddr) :
    ProbComp Bool :=
  (secp256k1KEM hp hord hn xCoordBytes).encaps (if b then a.2 else a.1).viewingPub >>= fun ck₁ =>
  PqStealth.mlkem1024KEM.encaps (if b then a.2 else a.1).encapsulationKey >>= fun ck₂ =>
  ($ᵗ (Fin 256)) >>= fun tag => ($ᵗ (ZMod Secp256k1.n)) >>= fun x =>
  Prod.fst <$> (simulateQ romHashSpec.romImpl
    (romFinish hp hord (if b then a.2 else a.1)
      { ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 } tag x >>= adv a.1 a.2)).run ∅

/-- The point `x • G`, the stealth point of a uniform offset once the spending key has been
absorbed. -/
noncomputable def romBasePoint (x : ZMod Secp256k1.n) : Secp256k1Point :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  x • generator

/-- **G4.** The address oracle is queried at a uniform point of the generator's subgroup: the
spending key has dropped out. -/
noncomputable def romH4Branch (adv : ROMUnlinkAdv) (b : Bool) (a : RomMetaAddr × RomMetaAddr) :
    ProbComp Bool :=
  (secp256k1KEM hp hord hn xCoordBytes).encaps (if b then a.2 else a.1).viewingPub >>= fun ck₁ =>
  PqStealth.mlkem1024KEM.encaps (if b then a.2 else a.1).encapsulationKey >>= fun ck₂ =>
  ($ᵗ (Fin 256)) >>= fun tag => ($ᵗ (ZMod Secp256k1.n)) >>= fun x =>
  Prod.fst <$> (simulateQ romHashSpec.romImpl
    (romAddrQ (romBasePoint hp hord x) >>= fun addr =>
      adv a.1 a.2 ({ ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 }, (tag, addr)))).run ∅

/-- **The ciphertext-only adversary.** It sees only the two meta-addresses and the challenge
`(epk, ct)`, and simulates the view tag, the offset and the address oracle itself. -/
noncomputable def romCipherAdv (adv : ROMUnlinkAdv) :
    StealthScheme.UnlinkAdv RomMetaAddr RomCiphertext :=
  fun m0 m1 c => ($ᵗ (Fin 256)) >>= fun tag => ($ᵗ (ZMod Secp256k1.n)) >>= fun x =>
    Prod.fst <$> (simulateQ romHashSpec.romImpl
      (romAddrQ (romBasePoint hp hord x) >>= fun addr => adv m0 m1 (c, (tag, addr)))).run ∅
/-! ## The experiments

Each game of the chain, run over the key setup of `romUnlinkExp`. -/

variable (spendingPubGen : ProbComp Secp256k1Point)

/-- **G0.** The one-attempt game over the key setup. -/
noncomputable def romG0Exp (adv : ROMUnlinkAdv) (b : Bool) : ProbComp Bool :=
  romUnlinkSetup hp hord hn spendingPubGen >>= romUnlinkBranch hp hord hn 0 adv b

/-- **G1** over the key setup. -/
noncomputable def romG1Exp (adv : ROMUnlinkAdv) (b : Bool) : ProbComp Bool :=
  romUnlinkSetup hp hord hn spendingPubGen >>= romH1Branch hp hord hn adv b

/-- **G2** over the key setup. -/
noncomputable def romG2Exp (adv : ROMUnlinkAdv) (b : Bool) : ProbComp Bool :=
  romUnlinkSetup hp hord hn spendingPubGen >>= romH2Branch hp hord hn adv b

/-- **G3** over the key setup. -/
noncomputable def romG3Exp (adv : ROMUnlinkAdv) (b : Bool) : ProbComp Bool :=
  romUnlinkSetup hp hord hn spendingPubGen >>= romH3Branch hp hord hn adv b

/-- **G4** over the key setup. -/
noncomputable def romG4Exp (adv : ROMUnlinkAdv) (b : Bool) : ProbComp Bool :=
  romUnlinkSetup hp hord hn spendingPubGen >>= romH4Branch hp hord hn adv b

/-- The combiner-hit experiment over the key setup. -/
noncomputable def romH1HitExp (adv : ROMUnlinkAdv) (b : Bool) : ProbComp Bool :=
  romUnlinkSetup hp hord hn spendingPubGen >>= romH1Hit hp hord hn adv b

/-- The aux-hit experiment over the key setup. -/
noncomputable def romH2HitExp (adv : ROMUnlinkAdv) (b : Bool) : ProbComp Bool :=
  romUnlinkSetup hp hord hn spendingPubGen >>= romH2Hit hp hord hn adv b

/-! ## The reduction for hop H1 -/

/-- **The combiner-hit reduction.** It places the ML-KEM challenge key as recipient `b`'s
encapsulation key, generates everything else itself, runs the sender's tail and the adversary
against a fresh lazily sampled oracle, and reports whether the combiner was queried at the
challenge input built from the challenge key. -/
noncomputable def romOwReduction (adv : ROMUnlinkAdv) (b : Bool) :
    PqStealth.mlkem1024KEM.IND_CPA_Adversary where
  State := RomMetaAddr × RomMetaAddr × (Secp256k1Point × Vector UInt8 32)
  preChallenge ek := do
    let sp0 ← spendingPubGen
    let kv0 ← (secp256k1KEM hp hord hn xCoordBytes).keygen
    let ek0 ← if b then (fun ks => DecapsulationKey.ekPKE ks.2) <$> PqStealth.mlkem1024KEM.keygen
      else pure ek
    let sp1 ← spendingPubGen
    let kv1 ← (secp256k1KEM hp hord hn xCoordBytes).keygen
    let ek1 ← if b then pure ek
      else (fun ks => DecapsulationKey.ekPKE ks.2) <$> PqStealth.mlkem1024KEM.keygen
    let m0 : RomMetaAddr :=
      { spendingPub := sp0, viewingPub := kv0.1, encapsulationKey := ek0 }
    let m1 : RomMetaAddr :=
      { spendingPub := sp1, viewingPub := kv1.1, encapsulationKey := ek1 }
    let ck₁ ← (secp256k1KEM hp hord hn xCoordBytes).encaps (if b then m1 else m0).viewingPub
    pure (m0, m1, ck₁)
  postChallenge st ct k := do
    let ss ← ($ᵗ SharedSecret)
    (fun w => (w.2 (.inl (.inl (romCombInOf (if b then st.2.1 else st.1) st.2.2 (ct, k))))).isSome)
      <$> (simulateQ romHashSpec.romImpl (romAuxQ ss >>=
        romTail hp hord adv st.1 st.2.1 (if b then st.2.1 else st.1)
          { ephemeralPub := st.2.2.1, kemCiphertext := ct })).run ∅

/-- The ML-KEM-1024 reduction adversary of the random-oracle capstone. -/
noncomputable abbrev romReducedAdv (adv : ROMUnlinkAdv) :=
  KEM.redAdv₂ (secp256k1KEM hp hord hn xCoordBytes)
    (scheme3AdvReduce spendingPubGen (romCipherAdv hp hord adv))

/-! ## The hops -/

/-- **Hop H1, one key pair.** For fixed meta-addresses, replacing the sender's combiner answer by
an independent uniform value changes each outcome by at most the probability that the run caches
the challenge combiner input. -/
private theorem prEvent_romUnlinkBranch_zero_le (adv : ROMUnlinkAdv) (b : Bool)
    (a : RomMetaAddr × RomMetaAddr) (v : Bool) :
    Pr{let z ← romUnlinkBranch hp hord hn 0 adv b a}[z = v] ≤
      Pr{let z ← romH1Branch hp hord hn adv b a}[z = v] +
        Pr{let z ← romH1Hit hp hord hn adv b a}[z = true] := by
  rw [romUnlinkBranch_zero_eq]
  unfold romH1Branch romH1Hit
  refine prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun ck₁ => ?_
  refine prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun ck₂ => ?_
  exact prEvent_romRun_query_fst_le (pub := romHashSpec)
    (.inl (.inl (romCombInOf (if b then a.2 else a.1) ck₁ ck₂)))
    (fun ss => romAuxQ ss >>= romTail hp hord adv a.1 a.2 (if b then a.2 else a.1)
      { ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 }) v

/-- **Hop H1.** Replacing the sender's combiner answer by an independent uniform value changes
each outcome by at most the probability that the run caches the challenge combiner input. -/
theorem prEvent_romG0Exp_le (adv : ROMUnlinkAdv) (b : Bool) (v : Bool) :
    Pr{let z ← romG0Exp hp hord hn spendingPubGen adv b}[z = v] ≤
      Pr{let z ← romG1Exp hp hord hn spendingPubGen adv b}[z = v] +
        Pr{let z ← romH1HitExp hp hord hn spendingPubGen adv b}[z = true] := by
  unfold romG0Exp romG1Exp romH1HitExp
  exact prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun a =>
    prEvent_romUnlinkBranch_zero_le hp hord hn adv b a v

/-- **Hop H2, one key pair.** For fixed meta-addresses, replacing the tag/offset answer at the
fresh shared secret by an independent uniform pair changes each outcome by at most the
probability that the run caches that shared secret at the aux oracle. -/
private theorem prEvent_romH1Branch_le (adv : ROMUnlinkAdv) (b : Bool)
    (a : RomMetaAddr × RomMetaAddr) (v : Bool) :
    Pr{let z ← romH1Branch hp hord hn adv b a}[z = v] ≤
      Pr{let z ← romH2Branch hp hord hn adv b a}[z = v] +
        Pr{let z ← romH2Hit hp hord hn adv b a}[z = true] := by
  unfold romH1Branch romH2Branch romH2Hit
  refine prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun ck₁ => ?_
  refine prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun ck₂ => ?_
  refine le_trans ?_ (add_le_add
    (le_of_eq ((evalDistEq_bind_const ($ᵗ SharedSecret) _).prEvent_eq _)) le_rfl)
  refine prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun ss => ?_
  exact prEvent_romRun_query_fst_le (pub := romHashSpec) (.inl (.inr ss))
    (romTail hp hord adv a.1 a.2 (if b then a.2 else a.1)
      { ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 }) v

/-- **Hop H2.** Replacing the tag/offset answer at the fresh shared secret by an independent
uniform pair changes each outcome by at most the probability that the run caches that shared
secret at the aux oracle. -/
theorem prEvent_romG1Exp_le (adv : ROMUnlinkAdv) (b : Bool) (v : Bool) :
    Pr{let z ← romG1Exp hp hord hn spendingPubGen adv b}[z = v] ≤
      Pr{let z ← romG2Exp hp hord hn spendingPubGen adv b}[z = v] +
        Pr{let z ← romH2HitExp hp hord hn spendingPubGen adv b}[z = true] := by
  unfold romG1Exp romG2Exp romH2HitExp
  exact prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun a =>
    prEvent_romH1Branch_le hp hord hn adv b a v

/-- The offset of a uniform digest is within `2 * offsetBadRate` of a uniform scalar: it agrees
with the cast of the digest unless the digest is unusable, and the cast of a uniform 256-bit
value has the exact modular-reduction distance from uniform. -/
private theorem measureETVDist_offsetOfDigestTotal_uniform_le :
    measureETVDist (offsetOfDigestTotal <$> ($ᵗ (Fin (2 ^ 256)) : ProbComp (Fin (2 ^ 256))))
      ($ᵗ (ZMod Secp256k1.n) : ProbComp (ZMod Secp256k1.n)) ≤
        ENNReal.ofReal (2 * offsetBadRate) := by
  have h1 : measureETVDist
      (offsetOfDigestTotal <$> ($ᵗ (Fin (2 ^ 256)) : ProbComp (Fin (2 ^ 256))))
      ((fun d : Fin (2 ^ 256) => (d.val : ZMod Secp256k1.n)) <$>
        ($ᵗ (Fin (2 ^ 256)) : ProbComp (Fin (2 ^ 256)))) ≤ ENNReal.ofReal offsetBadRate := by
    rw [← bind_pure_comp, ← bind_pure_comp]
    refine (measureETVDist_bind_left_le_prEvent_of_evalDistEq _ _ _
      (fun d => offsetBad d.val = true) fun d hd => ?_).trans ?_
    · have hlt : d.val < Secp256k1.n := by
        simp only [offsetBad, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hd
        exact hd.2
      rw [offsetOfDigestTotal_of_lt d hlt]
    · exact prEvent_uniform_offsetBad_eq.le
  have h2 : measureETVDist
      ((fun d : Fin (2 ^ 256) => (d.val : ZMod Secp256k1.n)) <$>
        ($ᵗ (Fin (2 ^ 256)) : ProbComp (Fin (2 ^ 256))))
      ($ᵗ (ZMod Secp256k1.n) : ProbComp (ZMod Secp256k1.n)) ≤ ENNReal.ofReal offsetBadRate := by
    have hr : 2 ^ 256 % Secp256k1.n ≤ 2 ^ 256 - Secp256k1.n + 1 := by decide +kernel
    have hn0 : (Secp256k1.n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    rw [SampleableType.measureETVDist_natCast_uniformSample_zmod, ofReal_offsetBadRate]
    calc ((2 ^ 256 % Secp256k1.n * (Secp256k1.n - 2 ^ 256 % Secp256k1.n) : Nat) : ℝ≥0∞) /
          (Secp256k1.n * (2 ^ 256 : Nat))
        ≤ ((Secp256k1.n * (2 ^ 256 % Secp256k1.n) : Nat) : ℝ≥0∞) /
          (Secp256k1.n * (2 ^ 256 : Nat)) :=
          ENNReal.div_le_div_right (Nat.cast_le.2 ((Nat.mul_le_mul_left _
            (Nat.sub_le _ _)).trans_eq (Nat.mul_comm _ _))) _
      _ = ((2 ^ 256 % Secp256k1.n : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
          rw [Nat.cast_mul]
          exact ENNReal.mul_div_mul_left _ _ hn0 (ENNReal.natCast_ne_top _)
      _ ≤ ((2 ^ 256 - Secp256k1.n + 1 : Nat) : ℝ≥0∞) / 2 ^ 256 := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact ENNReal.div_le_div_right (Nat.cast_le.2 hr) _
  refine (measureETVDist_triangle _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← ENNReal.ofReal_add offsetBadRate_nonneg offsetBadRate_nonneg, two_mul]

/-- **Hop H3.** The offset of a uniform digest is within `2 * offsetBadRate` of a uniform
scalar. -/
theorem measureETVDist_romG2Exp_le (adv : ROMUnlinkAdv) (b : Bool) :
    measureETVDist (romG2Exp hp hord hn spendingPubGen adv b)
      (romG3Exp hp hord hn spendingPubGen adv b) ≤ ENNReal.ofReal (2 * offsetBadRate) := by
  unfold romG2Exp romG3Exp
  refine measureETVDist_bind_left_le_of_forall_le _ _ _ fun a => ?_
  unfold romH2Branch romH3Branch
  refine measureETVDist_bind_left_le_of_forall_le _ _ _ fun ck₁ => ?_
  refine measureETVDist_bind_left_le_of_forall_le _ _ _ fun ck₂ => ?_
  rw [SampleableType.uniformSample_prod_eq_bind, bind_assoc]
  refine measureETVDist_bind_left_le_of_forall_le _ _ _ fun tag => ?_
  simp only [bind_assoc, pure_bind, romTail]
  have h := measureETVDist_bind_right_le
    (offsetOfDigestTotal <$> ($ᵗ (Fin (2 ^ 256)) : ProbComp (Fin (2 ^ 256))))
    ($ᵗ (ZMod Secp256k1.n)) fun x => Prod.fst <$> (simulateQ romHashSpec.romImpl
      (romFinish hp hord (if b then a.2 else a.1)
        { ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 } tag x >>= adv a.1 a.2)).run ∅
  rw [bind_map_left] at h
  exact h.trans measureETVDist_offsetOfDigestTotal_uniform_le

/-- **Hop H4.** With honest spending keys the stealth point of a uniform offset is a uniform
point of the generator's subgroup, so the spending key drops out. -/
theorem romG3Exp_evalDistEq_romG4Exp (hspend : HonestSpendingKeys hp hord spendingPubGen)
    (adv : ROMUnlinkAdv) (b : Bool) :
    romG3Exp hp hord hn spendingPubGen adv b =ᵈ romG4Exp hp hord hn spendingPubGen adv b := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  unfold romG3Exp romG4Exp
  refine EvalDistEq.bind_congr_of_support _ fun a ha => ?_
  have hpk := mem_pkSupport_of_mem_anonSetup _ ha
  have hm : (if b then a.2 else a.1) ∈ pkSupport (romHybrid hp hord hn spendingPubGen) := by
    cases b
    · exact hpk.1
    · exact hpk.2
  obtain ⟨s, hs⟩ := hspend _ (spendingPub_mem_of_mem_pkSupport spendingPubGen _ hm)
  unfold romH3Branch romH4Branch
  refine EvalDistEq.bind_right _ fun ck₁ => ?_
  refine EvalDistEq.bind_right _ fun ck₂ => ?_
  refine EvalDistEq.bind_right _ fun tag => ?_
  have e : ∀ x : ZMod Secp256k1.n,
      romStealthPoint hp hord (if b then a.2 else a.1).spendingPub x =
        romBasePoint hp hord (s + x) := fun x => by
    simp only [romStealthPoint, romBasePoint, hs, add_smul]
  simp only [romFinish, e, bind_assoc, pure_bind]
  have h := (map_add_uniform_evalDistEq (id : ZMod Secp256k1.n → ZMod Secp256k1.n) s).bind_left
    fun y => Prod.fst <$> (simulateQ romHashSpec.romImpl
      (romAddrQ (romBasePoint hp hord y) >>= fun addr =>
        adv a.1 a.2 ({ ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 }, (tag, addr)))).run ∅
  simpa only [bind_map_left, id_map, id] using h

/-- **Hop H5.** `G4` is the anonymity game of the scheme-3 hybrid for the ciphertext-only
adversary `romCipherAdv`. -/
theorem romG4Exp_eq_anonBranch (adv : ROMUnlinkAdv) (b : Bool) :
    romG4Exp hp hord hn spendingPubGen adv b =
      (romHybrid hp hord hn spendingPubGen).anonSetup >>=
        (romHybrid hp hord hn spendingPubGen).anonBranch (romCipherAdv hp hord adv) b := by
  unfold romG4Exp
  refine bind_congr fun a => ?_
  unfold romH4Branch KEM.anonBranch romCipherAdv
  simp only [scheme3HybridKEM, KEM.parallel, bind_assoc, pure_bind]

/-- A probability bounded by `q * 2^-256` is at most `q / 2^256` as a real number. -/
private theorem toReal_le_div_of_le_mul_inv {x : ℝ≥0∞} {q : Nat}
    (h : x ≤ q * (2 ^ 256 : ℝ≥0∞)⁻¹) : x.toReal ≤ (q : ℝ) / 2 ^ 256 := by
  have htop : (q : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q)
      (ENNReal.inv_ne_top.2 (pow_ne_zero _ (by norm_num)))
  refine (ENNReal.toReal_mono htop h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, div_eq_mul_inv]

/-- The run whose final cache hop H1 inspects, after both encapsulations: a fresh uniform shared
secret, the tag/offset query at it and the sender's tail, reporting whether the final combiner cache
holds the input built from the ML-KEM ciphertext `ct` and key `k`. -/
private noncomputable def romH1HitRun (adv : ROMUnlinkAdv) (m0 m1 m : RomMetaAddr)
    (ck₁ : Secp256k1Point × Vector UInt8 32) (ct : Ct1024) (k : SharedSecret) : ProbComp Bool :=
  ($ᵗ SharedSecret) >>= fun ss =>
  (fun w => (w.2 (.inl (.inl (romCombInOf m ck₁ (ct, k))))).isSome) <$>
    (simulateQ romHashSpec.romImpl (romAuxQ ss >>=
      romTail hp hord adv m0 m1 m { ephemeralPub := ck₁.1, kemCiphertext := ct })).run ∅

omit hn in
/-- The tag/offset query followed by the sender's tail makes no more combiner queries than the
adversary. -/
private theorem isQueryBoundP_romAuxQ_bind_romTail_comb (adv : ROMUnlinkAdv) (qC : Nat)
    (hqC : ∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomCombQuery t = true) qC)
    (m0 m1 m : RomMetaAddr) (c : RomCiphertext) (ss : SharedSecret) :
    IsQueryBoundP (romAuxQ ss >>= romTail hp hord adv m0 m1 m c)
      (fun t => isRomCombQuery t = true) qC := by
  unfold romAuxQ
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl Bool.false_ne_true, fun td => ?_⟩
  unfold romTail romFinish romAddrQ
  rw [bind_assoc]
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl Bool.false_ne_true, fun u => ?_⟩
  rw [pure_bind]
  exact hqC _ _ _

omit hn in
/-- With an independent uniform ML-KEM key the challenge combiner input is uniform in its last
component, so the run caches it with probability at most `qC * 2^-256`. -/
private theorem prEvent_romH1HitRun_uniform_le (adv : ROMUnlinkAdv) (qC : Nat)
    (hqC : ∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomCombQuery t = true) qC)
    (m0 m1 m : RomMetaAddr) (ck₁ : Secp256k1Point × Vector UInt8 32) (ct : Ct1024) :
    Pr{let z ← (($ᵗ SharedSecret) >>= fun k => romH1HitRun hp hord adv m0 m1 m ck₁ ct k)}[
      z = true] ≤ qC * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  unfold romH1HitRun
  rw [prEvent_eq_evalDist_singleton, OracleComp.evalDist_bind_bind_swap,
    ← prEvent_eq_evalDist_singleton]
  refine prEvent_bind_le_of_forall_le _ _ _ fun ss => ?_
  have hinj : Function.Injective fun k : SharedSecret =>
      (Sum.inl (Sum.inl (romCombInOf m ck₁ (ct, k))) :
        (RomCombIn ⊕ SharedSecret) ⊕ Secp256k1Point) := fun k k' h =>
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj
      (Sum.inl_injective (Sum.inl_injective h))).2).2).2).2).2
  have h := prEvent_romRun_cached_le (pub := romHashSpec)
    (Set.range fun x : RomCombIn =>
      (Sum.inl (Sum.inl x) : (RomCombIn ⊕ SharedSecret) ⊕ Secp256k1Point))
    (fun t => isRomCombQuery t = true) (by rintro _ ⟨x, rfl⟩; rfl)
    (romAuxQ ss >>= romTail hp hord adv m0 m1 m { ephemeralPub := ck₁.1, kemCiphertext := ct })
    (isQueryBoundP_romAuxQ_bind_romTail_comb hp hord adv qC hqC _ _ _ _ _) ($ᵗ SharedSecret)
    (fun k => Sum.inl (Sum.inl (romCombInOf m ck₁ (ct, k)))) (fun k => ⟨_, rfl⟩)
    (prEvent_sharedSecret_injective_le _ hinj)
  simpa only [map_bind, Functor.map_map] using h

/-- **Random-key side of hop H1.** In the reduction's IND-CPA experiment with an independent
uniform key, the hit event has probability at most `qC * 2^-256`. -/
private theorem prEvent_indCpaRand_romOwReduction_le (adv : ROMUnlinkAdv) (qC : Nat)
    (hqC : ∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomCombQuery t = true) qC)
    (b : Bool) :
    Pr{let z ← (KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp
        (romOwReduction hp hord hn spendingPubGen adv b) false)}[z = true] ≤
      qC * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have hexp : KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp
      (romOwReduction hp hord hn spendingPubGen adv b) false =
      PqStealth.mlkem1024KEM.keygen >>= fun ks =>
      (romOwReduction hp hord hn spendingPubGen adv b).preChallenge ks.1 >>= fun st =>
      PqStealth.mlkem1024KEM.encaps ks.1 >>= fun ck => ($ᵗ SharedSecret) >>= fun k =>
        romH1HitRun hp hord adv st.1 st.2.1 (if b then st.2.1 else st.1) st.2.2 ck.1 k := rfl
  rw [hexp]
  refine prEvent_bind_le_of_forall_le _ _ _ fun ks => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun st => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun ck => ?_
  exact prEvent_romH1HitRun_uniform_le hp hord adv qC hqC _ _ _ _ _

/-- The encapsulation key stored in an honestly generated ML-KEM-1024 decapsulation key is the
generated encapsulation key. -/
private theorem ekPKE_eq_of_mem_support_keygen
    {ks : Ek1024 × Dk1024} (h : ks ∈ support PqStealth.mlkem1024KEM.keygen) :
    DecapsulationKey.ekPKE ks.2 = ks.1 := by
  have h' : ks ∈ support
      (MLKEM.keygen concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives) := h
  unfold MLKEM.keygen at h'
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h'
  obtain ⟨d, _, z, _, rfl⟩ := h'
  rfl

/-- **Real-key side of hop H1.** The combiner-hit experiment has the distribution of the
reduction's IND-CPA experiment with the real key: both make the same independent draws, in a
different order, and the reduction's unused uniform key is a dead draw. -/
private theorem evalDist_romH1HitExp_eq_indCpaReal (adv : ROMUnlinkAdv) (b : Bool) :
    𝒟[romH1HitExp hp hord hn spendingPubGen adv b] =
      𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp
        (romOwReduction hp hord hn spendingPubGen adv b) true] := by
  have hhit : ∀ a, romH1Hit hp hord hn adv b a =
      (secp256k1KEM hp hord hn xCoordBytes).encaps (if b then a.2 else a.1).viewingPub >>=
        fun ck₁ =>
      PqStealth.mlkem1024KEM.encaps (if b then a.2 else a.1).encapsulationKey >>= fun ck₂ =>
      romH1HitRun hp hord adv a.1 a.2 (if b then a.2 else a.1) ck₁ ck₂.1 ck₂.2 := fun _ => rfl
  have hexp : KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp
      (romOwReduction hp hord hn spendingPubGen adv b) true =
      PqStealth.mlkem1024KEM.keygen >>= fun ks =>
      Bind.bind (α := RomMetaAddr × RomMetaAddr × (Secp256k1Point × Vector UInt8 32))
        ((romOwReduction hp hord hn spendingPubGen adv b).preChallenge ks.1) fun st =>
      PqStealth.mlkem1024KEM.encaps ks.1 >>= fun ck => ($ᵗ SharedSecret) >>= fun _ =>
        romH1HitRun hp hord adv st.1 st.2.1 (if b then st.2.1 else st.1) st.2.2 ck.1 ck.2 := rfl
  unfold romH1HitExp
  rw [hexp]
  cases b
  · have hpre : ∀ ek, (romOwReduction hp hord hn spendingPubGen adv false).preChallenge ek =
        spendingPubGen >>= fun sp0 =>
        (secp256k1KEM hp hord hn xCoordBytes).keygen >>= fun kv0 =>
        spendingPubGen >>= fun sp1 =>
        (secp256k1KEM hp hord hn xCoordBytes).keygen >>= fun kv1 =>
        PqStealth.mlkem1024KEM.keygen >>= fun ke1 =>
        (secp256k1KEM hp hord hn xCoordBytes).encaps kv0.1 >>= fun ck₁ =>
        (pure ({ spendingPub := sp0, viewingPub := kv0.1, encapsulationKey := ek },
          { spendingPub := sp1, viewingPub := kv1.1,
            encapsulationKey := DecapsulationKey.ekPKE ke1.2 }, ck₁) :
          ProbComp (RomMetaAddr × RomMetaAddr × (Secp256k1Point × Vector UInt8 32))) := by
      intro ek
      simp only [romOwReduction, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_map_left]
    simp only [hhit, hpre, KEM.anonSetup, scheme3HybridKEM, KEM.parallel, bind_assoc, pure_bind,
      Bool.false_eq_true, ↓reduceIte]
    symm
    refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans (evalDist_bind_congr' _ fun sp0 => ?_)
    refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans (evalDist_bind_congr' _ fun kv0 => ?_)
    refine evalDist_bind_congr' _ fun ke0 => ?_
    refine evalDist_bind_congr' _ fun sp1 => ?_
    refine evalDist_bind_congr' _ fun kv1 => ?_
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ke1 hke1 => ?_
    rw [ekPKE_eq_of_mem_support_keygen hke1]
    refine evalDist_bind_congr' _ fun ck₁ => ?_
    refine evalDist_bind_congr' _ fun ck₂ => ?_
    exact OracleComp.evalDist_bind_const _ _
  · have hpre : ∀ ek, (romOwReduction hp hord hn spendingPubGen adv true).preChallenge ek =
        spendingPubGen >>= fun sp0 =>
        (secp256k1KEM hp hord hn xCoordBytes).keygen >>= fun kv0 =>
        PqStealth.mlkem1024KEM.keygen >>= fun ke0 =>
        spendingPubGen >>= fun sp1 =>
        (secp256k1KEM hp hord hn xCoordBytes).keygen >>= fun kv1 =>
        (secp256k1KEM hp hord hn xCoordBytes).encaps kv1.1 >>= fun ck₁ =>
        (pure
          ({ spendingPub := sp0, viewingPub := kv0.1,
             encapsulationKey := DecapsulationKey.ekPKE ke0.2 },
            { spendingPub := sp1, viewingPub := kv1.1, encapsulationKey := ek }, ck₁) :
          ProbComp (RomMetaAddr × RomMetaAddr × (Secp256k1Point × Vector UInt8 32))) := by
      intro ek
      simp only [romOwReduction, ↓reduceIte, pure_bind, bind_map_left]
    simp only [hhit, hpre, KEM.anonSetup, scheme3HybridKEM, KEM.parallel, bind_assoc, pure_bind,
      ↓reduceIte]
    symm
    refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans (evalDist_bind_congr' _ fun sp0 => ?_)
    refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans (evalDist_bind_congr' _ fun kv0 => ?_)
    refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans
      (OracleComp.evalDist_bind_congr_of_support _ _ _ fun ke0 hke0 => ?_)
    refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans (evalDist_bind_congr' _ fun sp1 => ?_)
    refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans (evalDist_bind_congr' _ fun kv1 => ?_)
    rw [ekPKE_eq_of_mem_support_keygen hke0]
    refine evalDist_bind_congr' _ fun ke1 => ?_
    refine evalDist_bind_congr' _ fun ck₁ => ?_
    refine evalDist_bind_congr' _ fun ck₂ => ?_
    exact OracleComp.evalDist_bind_const _ _

/-- **The cost of hop H1.** The combiner-hit experiment is the reduction's IND-CPA experiment
with the real key; with an independent uniform key the challenge input is uniform, so a run
making at most `qC` combiner queries caches it with probability at most `qC / 2 ^ 256`. -/
theorem prEvent_romH1HitExp_le (adv : ROMUnlinkAdv) (qC : Nat)
    (hqC : ∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomCombQuery t = true) qC)
    (b : Bool) :
    (Pr{let z ← romH1HitExp hp hord hn spendingPubGen adv b}[z = true]).toReal ≤
      (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
        (romOwReduction hp hord hn spendingPubGen adv b)).toReal + (qC : ℝ) / 2 ^ 256 := by
  have hreal : Pr{let z ← romH1HitExp hp hord hn spendingPubGen adv b}[z = true] =
      Pr{let z ← (KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp
        (romOwReduction hp hord hn spendingPubGen adv b) true)}[z = true] := by
    rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton,
      evalDist_romH1HitExp_eq_indCpaReal]
  have hdist := prEvent_true_toReal_le_add_boolDist
    (KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp
      (romOwReduction hp hord hn spendingPubGen adv b) true)
    (KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp
      (romOwReduction hp hord hn spendingPubGen adv b) false)
  have hrand := toReal_le_div_of_le_mul_inv
    (prEvent_indCpaRand_romOwReduction_le hp hord hn spendingPubGen adv qC hqC b)
  rw [hreal, indCpaAdvantage_toReal_eq]
  linarith

omit hn in
/-- The sender's tail makes no more aux queries than the adversary: publication is one address
query. -/
private theorem isQueryBoundP_romTail_aux (adv : ROMUnlinkAdv) (qA : Nat)
    (hqA : ∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomAuxQuery t = true) qA)
    (m0 m1 m : RomMetaAddr) (c : RomCiphertext) (td : Fin 256 × Fin (2 ^ 256)) :
    IsQueryBoundP (romTail hp hord adv m0 m1 m c td) (fun t => isRomAuxQuery t = true) qA := by
  unfold romTail romFinish romAddrQ
  rw [bind_assoc]
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl Bool.false_ne_true, fun u => ?_⟩
  rw [pure_bind]
  exact hqA _ _ _

/-- **The cost of hop H2.** The fresh shared secret is uniform and independent of the run, so a
run making at most `qA` aux queries caches it with probability at most `qA / 2 ^ 256`. -/
theorem prEvent_romH2HitExp_le (adv : ROMUnlinkAdv) (qA : Nat)
    (hqA : ∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomAuxQuery t = true) qA)
    (b : Bool) :
    (Pr{let z ← romH2HitExp hp hord hn spendingPubGen adv b}[z = true]).toReal ≤
      (qA : ℝ) / 2 ^ 256 := by
  refine toReal_le_div_of_le_mul_inv ?_
  unfold romH2HitExp romH2Hit
  refine prEvent_bind_le_of_forall_le _ _ _ fun a => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun ck₁ => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun ck₂ => ?_
  rw [prEvent_eq_evalDist_singleton, OracleComp.evalDist_bind_bind_swap,
    ← prEvent_eq_evalDist_singleton]
  refine prEvent_bind_le_of_forall_le _ _ _ fun td => ?_
  have h := prEvent_romRun_cached_le (pub := romHashSpec)
    (Set.range fun s : SharedSecret =>
      (Sum.inl (Sum.inr s) : (RomCombIn ⊕ SharedSecret) ⊕ Secp256k1Point))
    (fun t => isRomAuxQuery t = true) (by rintro _ ⟨s, rfl⟩; rfl)
    (romTail hp hord adv a.1 a.2 (if b then a.2 else a.1)
      { ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 } td)
    (isQueryBoundP_romTail_aux hp hord adv qA hqA _ _ _ _ _) ($ᵗ SharedSecret)
    (fun s => Sum.inl (Sum.inr s)) (fun s => ⟨s, rfl⟩)
    (prEvent_sharedSecret_injective_le _ (Sum.inl_injective.comp Sum.inr_injective))
  simpa only [map_bind, Functor.map_map] using h

/-- **Hop R.** Retrying costs at most `offsetBadRate` per branch. -/
theorem boolDistAdvantage_romUnlink_fuel_le (fuel : Nat) (adv : ROMUnlinkAdv) (b : Bool) :
    (romUnlinkSetup hp hord hn spendingPubGen >>=
        romUnlinkBranch hp hord hn fuel adv b).boolDistAdvantage
      (romG0Exp hp hord hn spendingPubGen adv b) ≤ offsetBadRate :=
  boolDistAdvantage_bind_le_of_measureETVDist_le _ _ _ offsetBadRate_nonneg
    fun a _ => measureETVDist_romUnlinkBranch_le hp hord hn fuel adv b a


/-! ## The capstone -/

/-- The per-branch cost of the chain `G0 → G4`. -/
noncomputable def romBranchCost (adv : ROMUnlinkAdv) (qC qA : Nat) (b : Bool) : ℝ :=
  (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
      (romOwReduction hp hord hn spendingPubGen adv b)).toReal
    + (qC : ℝ) / 2 ^ 256 + (qA : ℝ) / 2 ^ 256 + 2 * offsetBadRate

/-- The chain `G0 → G4` of one branch. -/
theorem boolDistAdvantage_romG0Exp_romG4Exp_le
    (hspend : HonestSpendingKeys hp hord spendingPubGen) (adv : ROMUnlinkAdv) (qC qA : Nat)
    (hqC : ∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomCombQuery t = true) qC)
    (hqA : ∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomAuxQuery t = true) qA)
    (b : Bool) :
    (romG0Exp hp hord hn spendingPubGen adv b).boolDistAdvantage
        (romG4Exp hp hord hn spendingPubGen adv b) ≤
      romBranchCost hp hord hn spendingPubGen adv qC qA b := by
  have h1 : (romG0Exp hp hord hn spendingPubGen adv b).boolDistAdvantage
      (romG1Exp hp hord hn spendingPubGen adv b) ≤
      (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
        (romOwReduction hp hord hn spendingPubGen adv b)).toReal + (qC : ℝ) / 2 ^ 256 :=
    (boolDistAdvantage_le_of_prEvent_le _ _ (prEvent_ne_top _)
      (prEvent_romG0Exp_le hp hord hn spendingPubGen adv b true)
      (prEvent_romG0Exp_le hp hord hn spendingPubGen adv b false)).trans
      (prEvent_romH1HitExp_le hp hord hn spendingPubGen adv qC hqC b)
  have h2 : (romG1Exp hp hord hn spendingPubGen adv b).boolDistAdvantage
      (romG2Exp hp hord hn spendingPubGen adv b) ≤ (qA : ℝ) / 2 ^ 256 :=
    (boolDistAdvantage_le_of_prEvent_le _ _ (prEvent_ne_top _)
      (prEvent_romG1Exp_le hp hord hn spendingPubGen adv b true)
      (prEvent_romG1Exp_le hp hord hn spendingPubGen adv b false)).trans
      (prEvent_romH2HitExp_le hp hord hn spendingPubGen adv qA hqA b)
  have hbad : (0 : ℝ) ≤ 2 * offsetBadRate := by
    have := offsetBadRate_nonneg
    linarith
  have h3 : (romG2Exp hp hord hn spendingPubGen adv b).boolDistAdvantage
      (romG3Exp hp hord hn spendingPubGen adv b) ≤ 2 * offsetBadRate := by
    refine (boolDistAdvantage_le_measureTVDist _ _).trans ?_
    rw [measureTVDist_eq_toReal_measureETVDist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (measureETVDist_romG2Exp_le hp hord hn spendingPubGen adv b)).trans_eq
      (ENNReal.toReal_ofReal hbad)
  have h4 : (romG2Exp hp hord hn spendingPubGen adv b).boolDistAdvantage
      (romG4Exp hp hord hn spendingPubGen adv b) ≤ 2 * offsetBadRate := by
    have heq := romG3Exp_evalDistEq_romG4Exp hp hord hn spendingPubGen hspend adv b
    rw [PFunctor.FreeM.boolDistAdvantage_comm _ (romG4Exp hp hord hn spendingPubGen adv b),
      ← boolDistAdvantage_congr_left heq (romG2Exp hp hord hn spendingPubGen adv b),
      ← PFunctor.FreeM.boolDistAdvantage_comm]
    exact h3
  have t1 := PFunctor.FreeM.boolDistAdvantage_triangle
    (romG0Exp hp hord hn spendingPubGen adv b) (romG1Exp hp hord hn spendingPubGen adv b)
    (romG4Exp hp hord hn spendingPubGen adv b)
  have t2 := PFunctor.FreeM.boolDistAdvantage_triangle
    (romG1Exp hp hord hn spendingPubGen adv b) (romG2Exp hp hord hn spendingPubGen adv b)
    (romG4Exp hp hord hn spendingPubGen adv b)
  unfold romBranchCost
  linarith

/-- **The random-oracle unlinkability bound for ERC-8441 scheme 3.** With every ERC hash a random
oracle, the unlinkability advantage of the retrying sender at any fuel is bounded by the two
ML-KEM-1024 SPR bounds of the named ciphertext-only reduction `romReducedAdv`, the ML-KEM-1024
IND-CPA advantages of the named combiner-hit reductions `romOwReduction`, the query-budget terms
`qC / 2 ^ 256` and `qA / 2 ^ 256` of each branch, and `6 * offsetBadRate` for the offset
rejection. The ML-KEM-1024 terms stay open; nothing here estimates them. -/
theorem erc8441_scheme3_rom_unlinkAdvantage_le
    (hspend : HonestSpendingKeys hp hord spendingPubGen) (adv : ROMUnlinkAdv) (qC qA : Nat)
    (hqC : ∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomCombQuery t = true) qC)
    (hqA : ∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomAuxQuery t = true) qA)
    (epsilonPrim epsilonKeyIdeal : ℝ) (fuel : Nat)
    (hPrim : ∀ b, primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (romReducedAdv hp hord hn spendingPubGen adv) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (romReducedAdv hp hord hn spendingPubGen adv)
      PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal) :
    romUnlinkAdvantage hp hord hn spendingPubGen fuel adv ≤
      (KEM.mlkem1024SprBound (romReducedAdv hp hord hn spendingPubGen adv) true epsilonPrim
          epsilonKeyIdeal
        + KEM.mlkem1024SprBound (romReducedAdv hp hord hn spendingPubGen adv) false epsilonPrim
          epsilonKeyIdeal)
      + ((KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
            (romOwReduction hp hord hn spendingPubGen adv true)).toReal
        + (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
            (romOwReduction hp hord hn spendingPubGen adv false)).toReal)
      + (2 * (qC : ℝ) / 2 ^ 256 + 2 * (qA : ℝ) / 2 ^ 256)
      + 6 * offsetBadRate := by
  have hanon : (romG4Exp hp hord hn spendingPubGen adv true).boolDistAdvantage
      (romG4Exp hp hord hn spendingPubGen adv false) ≤
      KEM.mlkem1024SprBound (romReducedAdv hp hord hn spendingPubGen adv) true epsilonPrim
          epsilonKeyIdeal
        + KEM.mlkem1024SprBound (romReducedAdv hp hord hn spendingPubGen adv) false epsilonPrim
          epsilonKeyIdeal := by
    rw [romG4Exp_eq_anonBranch, romG4Exp_eq_anonBranch,
      ← KEM.anonAdvantage_eq_branchDistAdvantage, scheme3HybridKEM_anonAdvantage_reduce]
    exact KEM.anonAdvantage_parallel_mlkem1024_le_mlwe _ _ _ _
      (secp256k1KEM_freeRider hp hord hn xCoordBytes) _ _ _ hPrim hKeyIdeal
  have hchain := fun b => boolDistAdvantage_romG0Exp_romG4Exp_le hp hord hn spendingPubGen hspend
    adv qC qA hqC hqA b
  have hR := fun b => boolDistAdvantage_romUnlink_fuel_le hp hord hn spendingPubGen fuel adv b
  have hcomm : ∀ (p q : ProbComp Bool), p.boolDistAdvantage q = q.boolDistAdvantage p :=
    PFunctor.FreeM.boolDistAdvantage_comm
  have t1 := PFunctor.FreeM.boolDistAdvantage_triangle
    (romUnlinkSetup hp hord hn spendingPubGen >>= romUnlinkBranch hp hord hn fuel adv true)
    (romG0Exp hp hord hn spendingPubGen adv true)
    (romUnlinkSetup hp hord hn spendingPubGen >>= romUnlinkBranch hp hord hn fuel adv false)
  have t2 := PFunctor.FreeM.boolDistAdvantage_triangle
    (romG0Exp hp hord hn spendingPubGen adv true)
    (romG4Exp hp hord hn spendingPubGen adv true)
    (romUnlinkSetup hp hord hn spendingPubGen >>= romUnlinkBranch hp hord hn fuel adv false)
  have t3 := PFunctor.FreeM.boolDistAdvantage_triangle
    (romG4Exp hp hord hn spendingPubGen adv true)
    (romG4Exp hp hord hn spendingPubGen adv false)
    (romUnlinkSetup hp hord hn spendingPubGen >>= romUnlinkBranch hp hord hn fuel adv false)
  have t4 := PFunctor.FreeM.boolDistAdvantage_triangle
    (romG4Exp hp hord hn spendingPubGen adv false)
    (romG0Exp hp hord hn spendingPubGen adv false)
    (romUnlinkSetup hp hord hn spendingPubGen >>= romUnlinkBranch hp hord hn fuel adv false)
  have e1 := hcomm (romG4Exp hp hord hn spendingPubGen adv false)
    (romG0Exp hp hord hn spendingPubGen adv false)
  have e2 := hcomm (romG0Exp hp hord hn spendingPubGen adv false)
    (romUnlinkSetup hp hord hn spendingPubGen >>= romUnlinkBranch hp hord hn fuel adv false)
  have hc0 := hchain true
  have hc1 := hchain false
  unfold romBranchCost at hc0 hc1
  rw [romUnlinkAdvantage_eq_branchDistAdvantage]
  linarith [hR true, hR false]


/-- **The capstone's hypotheses are simultaneously satisfiable.** The honest spending-key
generator witnesses `HonestSpendingKeys`, the adversary that queries nothing witnesses both query
budgets at `0`, and the two ML-KEM-1024 residuals are witnessed at their maxima over the hidden
bit. `#print axioms` cannot see a vacuous statement, so the capstone needs this. -/
theorem erc8441_scheme3_rom_hypotheses_inhabited :
    HonestSpendingKeys hp hord (spendingPubOfScalar hp hord hn) ∧
    ∃ (adv : ROMUnlinkAdv) (qC qA : Nat) (epsilonPrim epsilonKeyIdeal : ℝ),
      (∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomCombQuery t = true) qC) ∧
      (∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomAuxQuery t = true) qA) ∧
      (∀ b, primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (romReducedAdv hp hord hn (spendingPubOfScalar hp hord hn) adv) b ≤ epsilonPrim) ∧
      (∀ b, keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (romReducedAdv hp hord hn (spendingPubOfScalar hp hord hn) adv)
        PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal) := by
  classical
  refine ⟨honestSpendingKeys_spendingPubOfScalar hp hord hn,
    fun _ _ _ => (pure true : OracleComp RomWorld Bool), 0, 0,
    max (primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (romReducedAdv hp hord hn (spendingPubOfScalar hp hord hn)
          fun _ _ _ => (pure true : OracleComp RomWorld Bool)) false)
      (primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (romReducedAdv hp hord hn (spendingPubOfScalar hp hord hn)
          fun _ _ _ => (pure true : OracleComp RomWorld Bool)) true),
    max (keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (romReducedAdv hp hord hn (spendingPubOfScalar hp hord hn)
          fun _ _ _ => (pure true : OracleComp RomWorld Bool))
        PqStealth.mlkem1024CompressedUniformCiphertext false)
      (keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (romReducedAdv hp hord hn (spendingPubOfScalar hp hord hn)
          fun _ _ _ => (pure true : OracleComp RomWorld Bool))
        PqStealth.mlkem1024CompressedUniformCiphertext true),
    ?_, ?_, ?_, ?_⟩
  · intro m0 m1 ann
    exact isQueryBoundP_pure _ _ _
  · intro m0 m1 ann
    exact isQueryBoundP_pure _ _ _
  · intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _

end Hops

/-! ## The capstone with the SEC 2 facts supplied -/

/-- **The random-oracle unlinkability bound with the SEC 2 facts discharged.**
`erc8441_scheme3_rom_unlinkAdvantage_le` at the proved primality and point-order facts of
secp256k1, so `hp`, `hord` and `hn` are not parameters. -/
theorem erc8441_scheme3_rom_unlinkAdvantage_le_sec2
    (spendingPubGen : ProbComp Secp256k1Point)
    (hspend : HonestSpendingKeys Secp256k1.p_prime secp256k1_pointOrderDividesN spendingPubGen)
    (adv : ROMUnlinkAdv) (qC qA : Nat)
    (hqC : ∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomCombQuery t = true) qC)
    (hqA : ∀ m0 m1 ann, IsQueryBoundP (adv m0 m1 ann) (fun t => isRomAuxQuery t = true) qA)
    (epsilonPrim epsilonKeyIdeal : ℝ) (fuel : Nat)
    (hPrim : ∀ b, primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (romReducedAdv Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
        spendingPubGen adv) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (romReducedAdv Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
        spendingPubGen adv)
      PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal) :
    romUnlinkAdvantage Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
        spendingPubGen fuel adv ≤
      (KEM.mlkem1024SprBound (romReducedAdv Secp256k1.p_prime secp256k1_pointOrderDividesN
            Secp256k1.n_prime spendingPubGen adv) true epsilonPrim epsilonKeyIdeal
        + KEM.mlkem1024SprBound (romReducedAdv Secp256k1.p_prime secp256k1_pointOrderDividesN
            Secp256k1.n_prime spendingPubGen adv) false epsilonPrim epsilonKeyIdeal)
      + ((KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
            (romOwReduction Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
              spendingPubGen adv true)).toReal
        + (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
            (romOwReduction Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
              spendingPubGen adv false)).toReal)
      + (2 * (qC : ℝ) / 2 ^ 256 + 2 * (qA : ℝ) / 2 ^ 256)
      + 6 * offsetBadRate :=
  erc8441_scheme3_rom_unlinkAdvantage_le Secp256k1.p_prime secp256k1_pointOrderDividesN
    Secp256k1.n_prime spendingPubGen hspend adv qC qA hqC hqA epsilonPrim epsilonKeyIdeal fuel
    hPrim hKeyIdeal

end PqStealth.Erc8441
