import PqStealth.Foundations.Reorder
import PqStealth.KEM.KEMAnonymity.Oracle
import PqStealth.KEM.UnintendedKey
import PqStealth.MLKEM.MLKEM

/-!
# The unintended-key bound for ML-KEM

`UKG_Game` (`PqStealth/KEM/UnintendedKey.lean`) asks an adversary to name the *other* key's
decapsulation of the challenge ciphertext. For `MLKEM.asKEMScheme` that decapsulation is
`decapsInternal`, which returns the re-encryption key `k'` when the check passes and otherwise
`jReject z c`, an abstract keyed function of the key's secret seed `z`. Nothing about
`jReject` is provable (it is a field of `Primitives`, not SHAKE256), so the bound is a reduction.

* `JPred_Game`: the *two-key J-prediction game*. Two independent keys `z₀, z₁` are drawn; the
  adversary has an oracle for `J (z b) ·` under either key, picks samplers for a challenge input
  per key, then a hidden bit `b` selects the sampler; the adversary wins if its list of at most `q`
  guesses contains `J (z (!b)) c*`, the *other* key's value at the challenge. The challenge input
  is drawn by the game from the adversary's sampler, so an early guess of it (the pre-challenge
  oracle query at `c*`) is part of this game and not a separate term.
* `ukgToJPred`: the named reduction. It draws both K-PKE seeds itself, builds both keys without
  `z`, and answers every rejection value from the oracle.
* `UKG_Advantage_le_jpred`: for every adversary,
  `UKG_Advantage ≤ JPred_Advantage (ukgToJPred adv) + Pr[unintended key accepts c*]`.

The accept probability is the wrong-key re-encryption event `uAcc`; it is left as a named
probability and not bounded here. The two-key form is what keeps the reduction exact: the game
samples `b` after the pre-phase, as `UKG_Game` does, so no independent-sample reorder across the
adversary is needed and there is no factor-2 loss. See `docs/proofs/unintended-key-bound.md`.

## Main definitions

* `PqStealth.KEM.JPred_Advantage`: winning probability of the J-prediction game
* `PqStealth.KEM.rejFn`: the implicit-rejection function `J(z ‖ c)` as a keyed function
* `PqStealth.KEM.ukgToJPred`: the reduction from the unintended-key game to J-prediction

## Main statements

* `PqStealth.KEM.keygenInternal_fst_congr`: `keygenInternal`'s public key ignores `z`
* `PqStealth.KEM.UKG_Advantage_le_jpred`: bound by J-prediction plus the accept probability
-/

open MeasureTheory OracleComp MLKEM

namespace PqStealth

namespace KEM

/-! ### Two-key J-prediction game -/

/-- Oracle interface of the J-prediction game: uniform sampling, and a keyed function `J`
queryable under either of the two keys, answered `none` at the masked challenge input once the
challenge is out. -/
abbrev jpredSpec (I O : Type) := unifSpec + ((Bool × I) →ₒ Option O)

/-- Adversary for the J-prediction game. -/
structure JPred_Adversary (I O : Type) where
  /-- Internal state carried across the challenge. -/
  State : Type
  /-- Pre-challenge phase: queries `J` under either key and returns, for each hidden bit, the
  sampler of the challenge input. -/
  pre : OracleComp (jpredSpec I O) (State × (Bool → ProbComp I))
  /-- Post-challenge phase: sees the challenge input and outputs its guesses. -/
  guess : State → I → OracleComp (jpredSpec I O) (List O)

/-- Pre-challenge oracle of the J-prediction game: `J` under the selected key, everywhere. -/
def jpredPreImpl {Z I O : Type} (J : Z → I → O) (z : Bool → Z) :
    QueryImpl (jpredSpec I O) ProbComp :=
  (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) +
    (⟨fun (bi : Bool × I) => (pure (some (J (z bi.1) bi.2)) : ProbComp (Option O))⟩ :
      QueryImpl ((Bool × I) →ₒ Option O) ProbComp)

/-- Post-challenge oracle of the J-prediction game: as before, but `none` at the challenge
input under both keys. -/
def jpredPostImpl {Z I O : Type} [DecidableEq I] (J : Z → I → O) (z : Bool → Z) (cStar : I) :
    QueryImpl (jpredSpec I O) ProbComp :=
  (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) +
    (⟨fun (bi : Bool × I) =>
      (pure (if bi.2 = cStar then none else some (J (z bi.1) bi.2)) : ProbComp (Option O))⟩ :
      QueryImpl ((Bool × I) →ₒ Option O) ProbComp)

/-- The two-key J-prediction game. Both keys are drawn, the adversary queries `J` under either,
a hidden bit `b` selects its challenge sampler, and it wins if its list of at most `q` guesses
contains `J (z (!b))` at the challenge: the value under the key that did *not* produce it. -/
noncomputable def JPred_Game {Z I O : Type} [SampleableType Z] [DecidableEq I] [DecidableEq O]
    (J : Z → I → O) (q : ℕ) (adv : JPred_Adversary I O) : ProbComp Bool := do
  let z0 ← $ᵗ Z
  let z1 ← $ᵗ Z
  let z : Bool → Z := fun b => if b then z1 else z0
  let (st, D) ← simulateQ (jpredPreImpl J z) adv.pre
  let b ← $ᵗ Bool
  let cStar ← D b
  let gs ← simulateQ (jpredPostImpl J z cStar) (adv.guess st cStar)
  return decide (gs.length ≤ q ∧ J (z (!b)) cStar ∈ gs)

/-- The winning probability of the J-prediction game. This is the assumption on `J`. -/
noncomputable def JPred_Advantage {Z I O : Type} [SampleableType Z] [DecidableEq I] [DecidableEq O]
    (J : Z → I → O) (q : ℕ) (adv : JPred_Adversary I O) : ℝ :=
  ((ProbCompRuntime.probComp.evalDist (JPred_Game J q adv)) {true}).toReal

/-- The reduction's handler for the ANO-CCA oracle: uniform queries pass through, decapsulation
queries are answered by `loc`, which may query the keyed-function oracle. -/
def ukgRedImpl {I O C K : Type}
    (loc : Bool × C → OracleComp (jpredSpec I O) (Option K)) :
    QueryImpl (anonOracleSpec unifSpec C K) (OracleComp (jpredSpec I O)) :=
  (HasQuery.toQueryImpl (spec := unifSpec) (m := OracleComp (jpredSpec I O))) +
    (⟨loc⟩ : QueryImpl ((Bool × C) →ₒ Option K) (OracleComp (jpredSpec I O)))

theorem simulateQ_ukgRedImpl {I O C K α : Type}
    (r : QueryImpl ((Bool × I) →ₒ Option O) ProbComp)
    (loc : Bool × C → OracleComp (jpredSpec I O) (Option K))
    (real : Bool × C → ProbComp (Option K))
    (h : ∀ bc, simulateQ ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) + r)
      (loc bc) = real bc)
    (oa : OracleComp (anonOracleSpec unifSpec C K) α) :
    simulateQ ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) + r)
      (simulateQ (ukgRedImpl loc) oa) =
    simulateQ ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) +
      (⟨real⟩ : QueryImpl ((Bool × C) →ₒ Option K) ProbComp)) oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  ext t
  rcases t with t | x
  · simp only [QueryImpl.compose, ukgRedImpl]
    erw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl]
    simp only [HasQuery.toQueryImpl]
    exact QueryImpl.simulateQ_add_liftM_query_left _ _ t
  · exact h x

/-! ### ML-KEM -/

section MLK
variable {params : Params} (ring : NTTRingOps) (encoding : Encoding params)
  [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV]
  (prims : Primitives params encoding)

/-- The re-encryption half of `decapsInternal`. -/
def reenc (dk : DecapsulationKey params encoding) (c : Ciphertext params encoding) :
    SharedSecret × Ciphertext params encoding :=
  let m' := KPKE.decrypt ring encoding dk.dkPKE c
  let (k', r') := prims.gEncaps m' dk.ekHash
  (k', KPKE.encrypt ring encoding prims dk.ekPKE m' r')

/-- `decapsInternal` with the implicit-rejection value supplied from outside. -/
def decapsRej (dk : DecapsulationKey params encoding) (c : Ciphertext params encoding)
    (rej : SharedSecret) : SharedSecret :=
  if c = (reenc ring encoding prims dk c).2 then (reenc ring encoding prims dk c).1 else rej

theorem decapsInternal_eq_decapsRej (dk : DecapsulationKey params encoding)
    (c : Ciphertext params encoding) :
    decapsInternal ring encoding prims dk c =
      decapsRej ring encoding prims dk c (prims.jReject dk.z c.uEncoded c.vEncoded) := rfl

/-- Input of the rejection function: the two serialised ciphertext components. -/
abbrev RejIn (encoding : Encoding params) := encoding.EncodedU × encoding.EncodedV

/-- The two serialised components of a ciphertext. -/
def toRej (c : Ciphertext params encoding) : RejIn encoding := (c.uEncoded, c.vEncoded)

/-- A ciphertext from its two serialised components. -/
def ofRej (uv : RejIn encoding) : Ciphertext params encoding := ⟨uv.1, uv.2⟩

omit [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV] in
theorem ofRej_toRej (c : Ciphertext params encoding) : ofRej encoding (toRej encoding c) = c := rfl

omit [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV] in
theorem toRej_fst (c : Ciphertext params encoding) : (toRej encoding c).1 = c.uEncoded := rfl

omit [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV] in
theorem toRej_snd (c : Ciphertext params encoding) : (toRej encoding c).2 = c.vEncoded := rfl

/-- The implicit-rejection function `J(z ‖ c)` of ML-KEM, as a keyed function of the serialised
ciphertext components. It is the `J` of the J-prediction game. -/
def rejFn : Seed32 → RejIn encoding → SharedSecret := fun z uv => prims.jReject z uv.1 uv.2

/-- A decapsulation query under key `dkf b'`, with the rejection value fetched from the oracle. -/
def locDecaps (dkf : Bool → DecapsulationKey params encoding) (bc : Bool × Ciphertext params encoding) :
    OracleComp (jpredSpec (RejIn encoding) SharedSecret) (Option SharedSecret) := do
  let r ← (query (spec := jpredSpec (RejIn encoding) SharedSecret)
    (Sum.inr (bc.1, toRej encoding bc.2)) :
      OracleComp (jpredSpec (RejIn encoding) SharedSecret) (Option SharedSecret))
  return r.map (decapsRej ring encoding prims (dkf bc.1) bc.2)


/-- Post-challenge variant: the challenge ciphertext is masked under both keys. -/
def locDecapsPost (cStar : Ciphertext params encoding)
    (dkf : Bool → DecapsulationKey params encoding) (bc : Bool × Ciphertext params encoding) :
    OracleComp (jpredSpec (RejIn encoding) SharedSecret) (Option SharedSecret) :=
  if bc.2 = cStar then pure none else locDecaps ring encoding prims dkf bc

/-- The reduction from the unintended-key game to the J-prediction game. It samples both
seeds `d`, builds both keys with no `z`, and answers every rejection value from the oracle. -/
noncomputable def ukgToJPred
    (adv : UKG_Adversary unifSpec (EncapsulationKey params encoding)
      (Ciphertext params encoding) SharedSecret) :
    JPred_Adversary (RejIn encoding) SharedSecret where
  State := adv.State × (Bool → DecapsulationKey params encoding)
  pre := do
    let d0 ← (liftM ($ᵗ Seed32) : OracleComp (jpredSpec (RejIn encoding) SharedSecret) Seed32)
    let d1 ← (liftM ($ᵗ Seed32) : OracleComp (jpredSpec (RejIn encoding) SharedSecret) Seed32)
    let ke0 := keygenInternal ring encoding prims d0 d0
    let ke1 := keygenInternal ring encoding prims d1 d1
    let dkf : Bool → DecapsulationKey params encoding := fun b => if b then ke1.2 else ke0.2
    let st ← simulateQ (ukgRedImpl (locDecaps ring encoding prims dkf)) (adv.pre ke0.1 ke1.1)
    return ((st, dkf), fun b =>
      (fun x => toRej encoding x.1) <$>
        (asKEMScheme ring encoding prims).encaps (if b then ke1.1 else ke0.1))
  guess := fun s uv =>
    simulateQ (ukgRedImpl (locDecapsPost ring encoding prims (ofRej encoding uv) s.2))
      (adv.guess s.1 (ofRej encoding uv))

/-- What one run of the unintended-key game ends with: the adversary's guesses, the unintended
key, and the challenge ciphertext. -/
abbrev UKGData (encoding : Encoding params) :=
  List SharedSecret × DecapsulationKey params encoding × Ciphertext params encoding

/-- The run of the unintended-key game for ML-KEM, stopped before its final observation. -/
noncomputable def ukgData
    (adv : UKG_Adversary unifSpec (EncapsulationKey params encoding)
      (Ciphertext params encoding) SharedSecret) : ProbComp (UKGData encoding) := do
  let d0 ← $ᵗ Seed32
  let z0 ← $ᵗ Seed32
  let d1 ← $ᵗ Seed32
  let z1 ← $ᵗ Seed32
  let ke0 := keygenInternal ring encoding prims d0 z0
  let ke1 := keygenInternal ring encoding prims d1 z1
  let st ← simulateQ (anoPreChallengeImpl (asKEMScheme ring encoding prims) ke0.2 ke1.2)
    (adv.pre ke0.1 ke1.1)
  let b ← $ᵗ Bool
  let (cStar, _) ← (asKEMScheme ring encoding prims).encaps (if b then ke1.1 else ke0.1)
  let gs ← simulateQ (anoPostChallengeImpl (asKEMScheme ring encoding prims) ke0.2 ke1.2 cStar)
    (adv.guess st cStar)
  return (gs, if b then ke0.2 else ke1.2, cStar)

/-- The adversary wins: at most `q` guesses, one of them the unintended key's answer. -/
def uWin (q : ℕ) (D : UKGData encoding) : Prop :=
  D.1.length ≤ q ∧ ∃ k ∈ D.1, decapsInternal ring encoding prims D.2.1 D.2.2 = k

/-- The unintended key's re-encryption check accepts the challenge ciphertext. -/
def uAcc (D : UKGData encoding) : Prop :=
  D.2.2 = (reenc ring encoding prims D.2.1 D.2.2).2

/-- The unintended key's rejection value is among the guesses. -/
def uHit (q : ℕ) (D : UKGData encoding) : Prop :=
  D.1.length ≤ q ∧ prims.jReject D.2.1.z D.2.2.uEncoded D.2.2.vEncoded ∈ D.1

instance (q : ℕ) (D : UKGData encoding) : Decidable (uWin ring encoding prims q D) := by
  unfold uWin; infer_instance

instance (D : UKGData encoding) : Decidable (uAcc ring encoding prims D) := by
  unfold uAcc; infer_instance

instance (q : ℕ) (D : UKGData encoding) : Decidable (uHit encoding prims q D) := by
  unfold uHit; infer_instance

theorem ukgGame_eq_data (q : ℕ)
    (adv : UKG_Adversary unifSpec (EncapsulationKey params encoding)
      (Ciphertext params encoding) SharedSecret) :
    UKG_Game (asKEMScheme ring encoding prims) ProbCompRuntime.probComp q adv =
      (do let D ← ukgData ring encoding prims adv
          return decide (uWin ring encoding prims q D)) := by
  simp only [UKG_Game, ukgData, uWin, asKEMScheme, MLKEM.keygen, map_bind, bind_assoc,
    map_pure, bind_pure_comp, bind_map_left, Functor.map_map, ProbCompRuntime.probComp_liftProbComp,
    Option.some.injEq]

/-- A win is a wrong-key accept or a hit on the rejection value. -/
theorem uWin_imp (q : ℕ) (D : UKGData encoding) :
    uWin ring encoding prims q D → uAcc ring encoding prims D ∨ uHit encoding prims q D := by
  rintro ⟨hlen, k, hk, hdec⟩
  by_cases hacc : uAcc ring encoding prims D
  · exact Or.inl hacc
  · refine Or.inr ⟨hlen, ?_⟩
    have : decapsInternal ring encoding prims D.2.1 D.2.2 =
        prims.jReject D.2.1.z D.2.2.uEncoded D.2.2.vEncoded := by
      rw [decapsInternal_eq_decapsRej, decapsRej]
      exact ite_eq_right_iff.mpr (fun h => absurd h hacc)
    rw [this] at hdec
    rwa [hdec]

theorem prEvent_uWin_le (q : ℕ)
    (adv : UKG_Adversary unifSpec (EncapsulationKey params encoding)
      (Ciphertext params encoding) SharedSecret) :
    prEvent (uWin ring encoding prims q <$> ukgData ring encoding prims adv) ≤
      prEvent (uAcc ring encoding prims <$> ukgData ring encoding prims adv) +
      prEvent (uHit encoding prims q <$> ukgData ring encoding prims adv) :=
  (prEvent_mono _ _ (fun D => uAcc ring encoding prims D ∨ uHit encoding prims q D)
    (uWin_imp ring encoding prims q)).trans
    (prEvent_or_le (ukgData ring encoding prims adv) (uAcc ring encoding prims) (uHit encoding prims q))


/-- The decapsulation keys of the real game, from the four seeds. -/
abbrev redKeys (d₀ d₁ : Seed32) : Bool → DecapsulationKey params encoding :=
  fun b => if b then (keygenInternal ring encoding prims d₁ d₁).2
    else (keygenInternal ring encoding prims d₀ d₀).2

/-- Pre-challenge handler substitution: running the reduction's decapsulation handler against the
`J` oracle is the real pre-challenge decapsulation oracle, with keys `keygenInternal d z`. -/
theorem sim_red_pre (d₀ z₀ d₁ z₁ : Seed32) {α : Type}
    (oa : OracleComp (anonOracleSpec unifSpec (Ciphertext params encoding) SharedSecret) α) :
    simulateQ (jpredPreImpl (fun (z : Seed32) (uv : RejIn encoding) => prims.jReject z uv.1 uv.2)
        (fun b => if b then z₁ else z₀))
      (simulateQ (ukgRedImpl (locDecaps ring encoding prims (redKeys ring encoding prims d₀ d₁))) oa) =
    simulateQ (anoPreChallengeImpl (asKEMScheme ring encoding prims)
      (keygenInternal ring encoding prims d₀ z₀).2 (keygenInternal ring encoding prims d₁ z₁).2) oa := by
  unfold jpredPreImpl
  rw [simulateQ_ukgRedImpl _ _ (fun bc => if bc.1 then
      (asKEMScheme ring encoding prims).decaps (keygenInternal ring encoding prims d₁ z₁).2 bc.2
      else (asKEMScheme ring encoding prims).decaps (keygenInternal ring encoding prims d₀ z₀).2 bc.2)]
  · rfl
  · intro bc
    obtain ⟨b, c⟩ := bc
    cases b <;>
    · simp only [locDecaps, simulateQ_bind, simulateQ_HasQuery_query, QueryImpl.add_apply_inr,
        pure_bind, simulateQ_pure, Option.map_some]
      rfl

/-- Post-challenge handler substitution; the challenge ciphertext is masked on both sides. -/
theorem sim_red_post (d₀ z₀ d₁ z₁ : Seed32) (cStar : Ciphertext params encoding) {α : Type}
    (oa : OracleComp (anonOracleSpec unifSpec (Ciphertext params encoding) SharedSecret) α) :
    simulateQ (jpredPostImpl (fun (z : Seed32) (uv : RejIn encoding) => prims.jReject z uv.1 uv.2)
        (fun b => if b then z₁ else z₀) (toRej encoding cStar))
      (simulateQ (ukgRedImpl (locDecapsPost ring encoding prims cStar
        (redKeys ring encoding prims d₀ d₁))) oa) =
    simulateQ (anoPostChallengeImpl (asKEMScheme ring encoding prims)
      (keygenInternal ring encoding prims d₀ z₀).2 (keygenInternal ring encoding prims d₁ z₁).2
      cStar) oa := by
  unfold jpredPostImpl
  rw [simulateQ_ukgRedImpl _ _ (fun bc => if bc.2 = cStar then return none else if bc.1 then
      (asKEMScheme ring encoding prims).decaps (keygenInternal ring encoding prims d₁ z₁).2 bc.2
      else (asKEMScheme ring encoding prims).decaps (keygenInternal ring encoding prims d₀ z₀).2 bc.2)]
  · rfl
  · intro bc
    obtain ⟨b, c⟩ := bc
    by_cases hc : c = cStar
    · subst hc
      simp only [locDecapsPost, ite_true, simulateQ_pure]
    · have hne : ¬ (toRej encoding c = toRej encoding cStar) := by
        intro h
        apply hc
        cases c
        cases cStar
        simp_all only [KPKE.Ciphertext.mk.injEq, not_and, toRej, Prod.mk.injEq]
      cases b <;>
      · simp only [locDecapsPost, hc, ite_false, locDecaps, simulateQ_bind,
          simulateQ_HasQuery_query, QueryImpl.add_apply_inr, pure_bind, simulateQ_pure,
          Option.map_some, hne]
        rfl

/-- The unintended-key game after the four seeds, ending in the rejection-hit observation. -/
noncomputable def ukgTailB (q : ℕ)
    (adv : UKG_Adversary unifSpec (EncapsulationKey params encoding)
      (Ciphertext params encoding) SharedSecret) (d₀ z₀ d₁ z₁ : Seed32) : ProbComp Bool := do
  let st ← simulateQ (anoPreChallengeImpl (asKEMScheme ring encoding prims)
      (keygenInternal ring encoding prims d₀ z₀).2 (keygenInternal ring encoding prims d₁ z₁).2)
    (adv.pre (keygenInternal ring encoding prims d₀ z₀).1 (keygenInternal ring encoding prims d₁ z₁).1)
  let b ← $ᵗ Bool
  let a ← (asKEMScheme ring encoding prims).encaps
    (if b then (keygenInternal ring encoding prims d₁ z₁).1
      else (keygenInternal ring encoding prims d₀ z₀).1)
  let gs ← simulateQ (anoPostChallengeImpl (asKEMScheme ring encoding prims)
      (keygenInternal ring encoding prims d₀ z₀).2 (keygenInternal ring encoding prims d₁ z₁).2 a.1)
      (adv.guess st a.1)
  return decide (uHit encoding prims q
      (gs, if b then (keygenInternal ring encoding prims d₀ z₀).2
        else (keygenInternal ring encoding prims d₁ z₁).2, a.1))

/-- The J-prediction game for the reduction after its four seeds. -/
noncomputable def jpredTailB (q : ℕ)
    (adv : UKG_Adversary unifSpec (EncapsulationKey params encoding)
      (Ciphertext params encoding) SharedSecret) (z₀ z₁ d₀ d₁ : Seed32) : ProbComp Bool := do
  let st ← simulateQ (anoPreChallengeImpl (asKEMScheme ring encoding prims)
      (keygenInternal ring encoding prims d₀ z₀).2 (keygenInternal ring encoding prims d₁ z₁).2)
    (adv.pre (keygenInternal ring encoding prims d₀ d₀).1 (keygenInternal ring encoding prims d₁ d₁).1)
  let b ← $ᵗ Bool
  let a ← (asKEMScheme ring encoding prims).encaps
    (if b then (keygenInternal ring encoding prims d₁ d₁).1
      else (keygenInternal ring encoding prims d₀ d₀).1)
  let gs ← simulateQ (anoPostChallengeImpl (asKEMScheme ring encoding prims)
      (keygenInternal ring encoding prims d₀ z₀).2 (keygenInternal ring encoding prims d₁ z₁).2 a.1)
      (adv.guess st a.1)
  return decide (gs.length ≤ q ∧
      prims.jReject (if (!b) = true then z₁ else z₀) a.1.uEncoded a.1.vEncoded ∈ gs)

omit [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV] in
/-- The public key of `keygenInternal` does not depend on `z`. -/
theorem keygenInternal_fst_congr (d z z' : Seed32) :
    (keygenInternal ring encoding prims d z).1 = (keygenInternal ring encoding prims d z').1 := by
  unfold keygenInternal
  generalize KPKE.keygenFromSeed ring encoding prims d = p
  obtain ⟨a, b⟩ := p
  rfl

omit [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV] in
/-- `keygenInternal` stores the seed `z` it is given. -/
theorem keygenInternal_snd_z (d z : Seed32) :
    (keygenInternal ring encoding prims d z).2.z = z := by
  unfold keygenInternal
  generalize KPKE.keygenFromSeed ring encoding prims d = p
  obtain ⟨a, b⟩ := p
  rfl

theorem ukgTailB_eq_jpredTailB (q : ℕ)
    (adv : UKG_Adversary unifSpec (EncapsulationKey params encoding)
      (Ciphertext params encoding) SharedSecret) (d₀ z₀ d₁ z₁ : Seed32) :
    ukgTailB ring encoding prims q adv d₀ z₀ d₁ z₁ = jpredTailB ring encoding prims q adv z₀ z₁ d₀ d₁ := by
  unfold ukgTailB jpredTailB
  rw [keygenInternal_fst_congr ring encoding prims d₀ z₀ d₀,
    keygenInternal_fst_congr ring encoding prims d₁ z₁ d₁]
  refine congrArg (Bind.bind _) (funext fun st => ?_)
  refine congrArg (Bind.bind _) (funext fun b => ?_)
  refine congrArg (Bind.bind _) (funext fun a => ?_)
  refine congrArg (Bind.bind _) (funext fun gs => ?_)
  cases b <;>
  · simp only [uHit, keygenInternal_snd_z, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false]

theorem prEvent_uHit_eq (q : ℕ)
    (adv : UKG_Adversary unifSpec (EncapsulationKey params encoding)
      (Ciphertext params encoding) SharedSecret) :
    prEvent (uHit encoding prims q <$> ukgData ring encoding prims adv) =
      ProbCompRuntime.probComp.evalDist
        (JPred_Game (fun (z : Seed32) (uv : RejIn encoding) => prims.jReject z uv.1 uv.2) q
          (ukgToJPred ring encoding prims adv)) {true} := by
  have hL : (do let D ← ukgData ring encoding prims adv
                return decide (uHit encoding prims q D)) =
      (do let d₀ ← $ᵗ Seed32; let z₀ ← $ᵗ Seed32; let d₁ ← $ᵗ Seed32; let z₁ ← $ᵗ Seed32
          ukgTailB ring encoding prims q adv d₀ z₀ d₁ z₁) := by
    simp only [ukgData, ukgTailB, map_bind, bind_pure_comp, Functor.map_map]
  have hR : JPred_Game (fun (z : Seed32) (uv : RejIn encoding) => prims.jReject z uv.1 uv.2) q
        (ukgToJPred ring encoding prims adv) =
      (do let z₀ ← $ᵗ Seed32; let z₁ ← $ᵗ Seed32; let d₀ ← $ᵗ Seed32; let d₁ ← $ᵗ Seed32
          jpredTailB ring encoding prims q adv z₀ z₁ d₀ d₁) := by
    simp only [JPred_Game, ukgToJPred, jpredTailB, simulateQ_bind, bind_assoc, bind_pure_comp,
      simulateQ_map, bind_map_left, sim_red_pre, sim_red_post, ofRej_toRej, toRej_fst, toRej_snd]
    simp only [jpredPreImpl, QueryImpl.simulateQ_add_liftM_left, QueryImpl.simulateQ_toQueryImpl]
    refine congrArg (Bind.bind _) (funext fun z0 => ?_)
    refine congrArg (Bind.bind _) (funext fun z1 => ?_)
    refine congrArg (Bind.bind _) (funext fun d0 => ?_)
    refine congrArg (Bind.bind _) (funext fun d1 => ?_)
    refine congrArg (Bind.bind _) (funext fun st => ?_)
    refine congrArg (Bind.bind _) (funext fun b => ?_)
    refine congrArg (Bind.bind _) (funext fun a => ?_)
    congr 1
    funext gs
    exact decide_eq_decide.mpr Iff.rfl
  rw [prEvent_eq_evalDist_decide, ProbCompRuntime.probComp_evalDist, hL, hR]
  refine congrArg (fun μ : Measure Bool => μ {true}) ?_
  refine (evalDist_perm₄ _ _ _ _ (ukgTailB ring encoding prims q adv)).trans ?_
  simp only [ukgTailB_eq_jpredTailB]

/-- Real-valued form of `w ≤ a + h` for finite `ENNReal` masses. -/
theorem toReal_le_add_toReal {w a h : ENNReal} (hle : w ≤ a + h) (ha : a ≠ ⊤) (hh : h ≠ ⊤) :
    w.toReal ≤ h.toReal + a.toReal := by
  rw [add_comm, ← ENNReal.toReal_add ha hh]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hh⟩) hle

/-- **The unintended-key bound for ML-KEM.** The advantage of any unintended-key adversary is at
most the two-key J-prediction advantage of the named reduction `ukgToJPred`, plus the probability
that the unintended key accepts the challenge ciphertext on re-encryption. -/
theorem UKG_Advantage_le_jpred (q : ℕ)
    (adv : UKG_Adversary unifSpec (EncapsulationKey params encoding)
      (Ciphertext params encoding) SharedSecret) :
    UKG_Advantage (asKEMScheme ring encoding prims) ProbCompRuntime.probComp q adv ≤
      JPred_Advantage (rejFn encoding prims) q (ukgToJPred ring encoding prims adv) +
        (prEvent (uAcc ring encoding prims <$> ukgData ring encoding prims adv)).toReal := by
  have h1 : ProbCompRuntime.probComp.evalDist
      (UKG_Game (asKEMScheme ring encoding prims) ProbCompRuntime.probComp q adv) {true} =
      prEvent (uWin ring encoding prims q <$> ukgData ring encoding prims adv) := by
    rw [ukgGame_eq_data, ProbCompRuntime.probComp_evalDist, prEvent_eq_evalDist_decide]
  have h2 := prEvent_uHit_eq ring encoding prims q adv
  unfold UKG_Advantage JPred_Advantage
  rw [h1]
  change _ ≤ (ProbCompRuntime.probComp.evalDist
    (JPred_Game (fun (z : Seed32) (uv : RejIn encoding) => prims.jReject z uv.1 uv.2) q
      (ukgToJPred ring encoding prims adv)) {true}).toReal + _
  rw [← h2]
  exact toReal_le_add_toReal (prEvent_uWin_le ring encoding prims q adv) (prEvent_ne_top _)
    (prEvent_ne_top _)

end MLK

end KEM
end PqStealth
