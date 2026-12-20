import PqStealth.CCAHybridSim
import VCVio.OracleComp.SimSemantics.StateT.UntilBad

open OracleComp OracleSpec MeasureTheory ENNReal

namespace PqStealth

namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}

/-- The data of one hop: the keys, the hidden bit, the challenge and the fresh challenge key. -/
structure HopCtx (PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K : Type) where
  /-- The leg-1 keys of the two slots. -/
  keys₁ : Bool → PK₁ × SK₁
  /-- The leg-2 keys of the two slots. -/
  keys₂ : Bool → PK₂ × SK₂
  /-- The hidden bit. -/
  b : Bool
  /-- The leg-1 challenge ciphertext. -/
  c₁s : C₁
  /-- The leg-1 challenge key. -/
  k₁s : K₁
  /-- The leg-2 challenge ciphertext. -/
  c₂s : C₂
  /-- The leg-2 challenge key. -/
  k₂s : K₂
  /-- The fresh challenge key of the hop. -/
  kStar : K

namespace HopCtx

variable [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂]

/-- The hybrid public key of slot `β`, as the simulator computes it from the secret keys. -/
def pkPair (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (β : Bool) : PK₁ × PK₂ :=
  (p₁ (ctx.keys₁ β).2, p₂ (ctx.keys₂ β).2)

/-- The combiner input of the challenge key. -/
def kPt (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂) :
    CombIn PK₁ PK₂ C₁ C₂ K₁ K₂ :=
  ((ctx.pkPair p₁ p₂ ctx.b).1, (ctx.pkPair p₁ p₂ ctx.b).2, ctx.c₁s, ctx.c₂s, ctx.k₁s, ctx.k₂s)

/-- The leg-2 key the other slot would derive from the challenge ciphertext. -/
def kOther (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (d₂ : SK₂ → C₂ → K₂) : K₂ :=
  d₂ (ctx.keys₂ (!ctx.b)).2 ctx.c₂s

/-- The combiner inputs that carry the challenge leg-2 ciphertext and one of the two candidate
leg-2 keys. -/
abbrev target (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (d₂ : SK₂ → C₂ → K₂)
    (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) : Prop :=
  x.2.2.2.1 = ctx.c₂s ∧ (x.2.2.2.2.2 = ctx.k₂s ∨ x.2.2.2.2.2 = ctx.kOther d₂)

/-- The slot whose hybrid public key the combiner input carries, if any. -/
def slotOf (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) : Option Bool :=
  if (x.1, x.2.1) = ctx.pkPair p₁ p₂ true then some true
  else if (x.1, x.2.1) = ctx.pkPair p₁ p₂ false then some false else none

/-- The combiner input is the decapsulation of slot `β` on the challenge leg-2 ciphertext. -/
abbrev linked (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (d₁ : SK₁ → C₁ → Option K₁)
    (d₂ : SK₂ → C₂ → K₂) (β : Bool) (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) : Prop :=
  x.2.2.2.1 = ctx.c₂s ∧ d₁ (ctx.keys₁ β).2 x.2.2.1 = some x.2.2.2.2.1 ∧
    x.2.2.2.2.2 = d₂ (ctx.keys₂ β).2 ctx.c₂s

/-- The merged state of the hop: the challenge answers of the linked slot points are folded into
the combiner table, the challenge point is `kStar`, and the challenge answers are cleared. -/
def merge (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K :=
  { s with
    comb := QueryCache.ofFn fun x =>
      if x = ctx.kPt p₁ p₂ then some ctx.kStar
      else match ctx.slotOf p₁ p₂ x with
        | some β => if ctx.linked d₁ d₂ β x then (s.chal (β, x.2.2.1)).or (s.comb x) else s.comb x
        | none => s.comb x
    chal := fun _ => none }

/-- The bad event of the hop: the two slots collide, a pre-challenge decapsulation used the
challenge leg-2 ciphertext, leg 2 fails on its own challenge, or the adversary queried the
challenge pair or the unintended pair. -/
def badS (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (d₂ : SK₂ → C₂ → K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) : Prop :=
  ctx.pkPair p₁ p₂ false = ctx.pkPair p₁ p₂ true ∨ ctx.c₂s ∈ s.dpre ∨
    d₂ (ctx.keys₂ ctx.b).2 ctx.c₂s ≠ ctx.k₂s ∨
    ∃ e ∈ s.dq, e.1 = ctx.c₂s ∧ (e.2 = ctx.k₂s ∨ e.2 = ctx.kOther d₂)

/-- No combiner input in the target set is cached. -/
def noTarget (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (d₂ : SK₂ → C₂ → K₂)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) : Prop :=
  ∀ x, ctx.target d₂ x → s.comb x = none

/-- The invariant of the hop: either the bad event holds or no target input is cached. -/
def inv (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (d₂ : SK₂ → C₂ → K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) : Prop :=
  ctx.badS p₁ p₂ d₂ s ∨ ctx.noTarget d₂ s

end HopCtx

/-- Every cached combiner entry is backed by a recorded leg-2 query or a pre-challenge decapsulation,
and the challenge answers are empty. -/
def preInv (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) : Prop :=
  (∀ i, s.chal i = none) ∧ ∀ x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂, (s.comb x).isSome →
    (x.2.2.2.1, x.2.2.2.2.2) ∈ s.dq ∨ x.2.2.2.1 ∈ s.dpre

/-- The hop context of a pre-challenge outcome with challenge key `v`. -/
def HopCtx.ofPre (π : HybPre St PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (v : K) :
    HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K :=
  { keys₁ := π.keys₁, keys₂ := π.keys₂, b := π.b, c₁s := π.c₁s, k₁s := π.k₁s,
    c₂s := π.c₂s, k₂s := π.k₂s, kStar := v }

section lemmas

variable [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂]

/-- Every key slot retained by a reachable pre-challenge outcome agrees with its public-key
reconstruction function. -/
theorem gamePre_support_pkPair [SampleableType K] (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂)
    {π : HybPre A.State PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K}
    (hπ : π ∈ support (gamePre kem₁ kem₂ p₁ p₂ A)) :
    ∀ β, p₁ (π.keys₁ β).2 = (π.keys₁ β).1 ∧
      p₂ (π.keys₂ β).2 = (π.keys₂ β).1 := by
  unfold gamePre at hπ
  simp only [support_bind, Set.mem_iUnion] at hπ
  obtain ⟨a₀, ha₀, b₀, hb₀, a₁, ha₁, b₁, hb₁, r, hr, b, hb, e₁, he₁, e₂, he₂,
    hπ⟩ := hπ
  simp only [support_pure, Set.mem_singleton_iff] at hπ
  subst π
  intro β
  cases β
  · exact ⟨hpk₁ a₀.1 a₀.2 ha₀, hpk₂ b₀.1 b₀.2 hb₀⟩
  · exact ⟨hpk₁ a₁.1 a₁.2 ha₁, hpk₂ b₁.1 b₁.2 hb₁⟩

/-- On game-pre support, the reconstructed challenge point is the stored-key challenge point. -/
theorem HopCtx.kPt_of_gamePre_support [SampleableType K] (kem₁ : KEM PK₁ SK₁ C₁ K₁)
    (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂)
    {π : HybPre A.State PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K}
    (hπ : π ∈ support (gamePre kem₁ kem₂ p₁ p₂ A)) (v : K) :
    (HopCtx.ofPre π v).kPt p₁ p₂ =
      ((π.keys₁ π.b).1, (π.keys₂ π.b).1, π.c₁s, π.c₂s, π.k₁s, π.k₂s) := by
  obtain ⟨h₁, h₂⟩ := gamePre_support_pkPair kem₁ kem₂ p₁ p₂ A hpk₁ hpk₂ hπ π.b
  simp only [HopCtx.kPt, HopCtx.pkPair, HopCtx.ofPre, h₁, h₂]

/-- The hop's state event agrees with the recorded game event on supported key slots. -/
theorem HopCtx.badS_iff_bad_of_gamePre_support [SampleableType K]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂)
    {π : HybPre A.State PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K}
    (hπ : π ∈ support (gamePre kem₁ kem₂ p₁ p₂ A)) (v : K)
    (d₂ : SK₂ → C₂ → K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K)
    (b' : Bool) :
    (HopCtx.ofPre π v).badS p₁ p₂ d₂ s ↔
      (⟨π.keys₁, π.keys₂, π.b, b', π.c₂s, π.k₂s, s⟩ :
        HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K).bad d₂ := by
  have h₀ := gamePre_support_pkPair kem₁ kem₂ p₁ p₂ A hpk₁ hpk₂ hπ false
  have h₁ := gamePre_support_pkPair kem₁ kem₂ p₁ p₂ A hpk₁ hpk₂ hπ true
  simp only [HopCtx.badS, HopCtx.pkPair, HopCtx.kOther, HopCtx.ofPre,
    HybRun.bad, HybRun.keyEq, HybRun.preHit, HybRun.decFail, HybRun.hitKey,
    HybRun.hitOther, h₀.1, h₀.2, h₁.1, h₁.2, Prod.mk.injEq]
  constructor
  · rintro (hk | hp | hd | ⟨e, he, hc, hk⟩)
    · exact Or.inl hk
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hd))
    · rcases hk with hk | hk
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hc ▸ hk ▸ he))))
      · have heq : e = (π.c₂s, d₂ (π.keys₂ (!π.b)).2 π.c₂s) :=
          Prod.ext hc hk
        exact Or.inr (Or.inr (Or.inr (Or.inr (heq ▸ he))))
  · rintro (hk | hp | hd | hh | hh)
    · exact Or.inl hk
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hd))
    · exact Or.inr (Or.inr (Or.inr ⟨(π.c₂s, π.k₂s), hh, rfl, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, hh, rfl, Or.inr rfl⟩))

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁] [DecidableEq K₂] in
/-- The empty simulator state satisfies the invariant. -/
theorem preInv_init : preInv (SimState.init : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :=
  ⟨fun _ => rfl, fun x hx => by
    simp only [SimState.init, QueryCache.empty_apply, Option.isSome_none] at hx
    exact False.elim (Bool.false_ne_true hx)⟩

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁] [DecidableEq K₂] in
/-- Without a bad event, no target input is cached. -/
theorem HopCtx.noTarget_of_preInv (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (p₁ : SK₁ → PK₁)
    (p₂ : SK₂ → PK₂) (d₂ : SK₂ → C₂ → K₂) {s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K}
    (hs : preInv s) (hb : ¬ ctx.badS p₁ p₂ d₂ s) : ctx.noTarget d₂ s := by
  intro x hx
  by_contra hne
  have hsome : (s.comb x).isSome = true := by
    cases h : s.comb x with
    | none => exact absurd h hne
    | some _ => rfl
  rcases hs.2 x (by simpa only using hsome) with hdq | hdp
  · exact hb (Or.inr (Or.inr (Or.inr ⟨_, hdq, hx.1, hx.2⟩)))
  · exact hb (Or.inr (Or.inl (hx.1 ▸ hdp)))

/-- With no challenge answers yet, merging only programs the challenge input. -/
theorem HopCtx.merge_of_chal_empty (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂) (d₁ : SK₁ → C₁ → Option K₁)
    (d₂ : SK₂ → C₂ → K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K)
    (hchal : ∀ i, s.chal i = none) :
    ctx.merge p₁ p₂ d₁ d₂ s =
      { s with comb := s.comb.cacheQuery (ctx.kPt p₁ p₂) ctx.kStar } := by
  unfold HopCtx.merge
  cases s with
  | mk comb chal dq dpre =>
    simp only
    congr 1
    · apply QueryCache.ext
      intro x
      by_cases hx : x = ctx.kPt p₁ p₂
      · subst x
        simp only [QueryCache.ofFn_apply, ↓reduceIte, QueryCache.cacheQuery_self]
      · simp only [QueryCache.ofFn_apply, hx, ↓reduceIte,
          QueryCache.cacheQuery_of_ne comb ctx.kStar hx]
        split
        · split
          · have hc : ∀ i, chal i = none := hchal
            simp only [hc, Option.none_or]
          · rfl
        · rfl
    · funext i
      exact (hchal i).symm

/-- An uncached challenge query samples its answer and programs the merged pre-state. -/
theorem roQuery_kPt_run_eq (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    [SampleableType K] (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (π : HybPre St PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (hpk₁ : p₁ (π.keys₁ π.b).2 = (π.keys₁ π.b).1)
    (hpk₂ : p₂ (π.keys₂ π.b).2 = (π.keys₂ π.b).1)
    (hchal : ∀ i, π.sim.chal i = none)
    (hfree : π.sim.comb
      ((π.keys₁ π.b).1, (π.keys₂ π.b).1, π.c₁s, π.c₂s, π.k₁s, π.k₂s) = none) :
    (roQuery (S := unifSpec) (K := K)
      ((π.keys₁ π.b).1, (π.keys₂ π.b).1, π.c₁s, π.c₂s, π.k₁s, π.k₂s)).run π.sim =
      (($ᵗ K : ProbComp K) >>= fun v =>
        pure (v, (HopCtx.ofPre π v).merge p₁ p₂ d₁ d₂ π.sim)) := by
  let x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂ :=
    ((π.keys₁ π.b).1, (π.keys₂ π.b).1, π.c₁s, π.c₂s, π.k₁s, π.k₂s)
  have hx (v : K) : (HopCtx.ofPre π v).kPt p₁ p₂ = x := by
    simp only [HopCtx.kPt, HopCtx.pkPair, HopCtx.ofPre, hpk₁, hpk₂]
    rfl
  change (fun r => (r.1, { π.sim with comb := r.2 })) <$>
      ((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle x).run π.sim.comb = _
  rw [randomOracle.run_eq, hfree]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind]
  apply bind_congr
  intro v
  rw [HopCtx.merge_of_chal_empty (HopCtx.ofPre π v) p₁ p₂ d₁ d₂ π.sim hchal, hx v]
  rfl

end lemmas

end KEM

end PqStealth

namespace PqStealth.KEM

section prePhase
variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}
variable [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

private theorem preInv_roQuery (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K)
    (hchal : ∀ i, s.chal i = none)
    (hrecord : ∀ y : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂, (s.comb y).isSome →
      (y.2.2.2.1, y.2.2.2.2.2) ∈ s.dq ∨ y.2.2.2.1 ∈ s.dpre)
    (hnew : (x.2.2.2.1, x.2.2.2.2.2) ∈ s.dq ∨ x.2.2.2.1 ∈ s.dpre)
    {z : K × SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K}
    (hz : z ∈ support ((roQuery (S := unifSpec) (K := K) x).run s)) : preInv z.2 := by
  change z ∈ support ((fun r => (r.1, { s with comb := r.2 })) <$>
    ((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle x).run s.comb) at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨r, hr, hz⟩ := hz
  subst z
  rw [randomOracle.run_eq] at hr
  cases hc : s.comb x with
  | some v =>
    simp only [hc, support_pure, Set.mem_singleton_iff] at hr
    subst r
    exact ⟨hchal, hrecord⟩
  | none =>
    simp only [hc, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨v, hv, hr⟩ := hr
    subst r
    constructor
    · exact hchal
    · intro y hy
      by_cases hxy : y = x
      · subst y
        exact hnew
      · apply hrecord y
        have heq : (s.comb.cacheQuery x v) y = s.comb y :=
          QueryCache.cacheQuery_of_ne s.comb v hxy
        simpa only [heq] using hy

/-- The pre-challenge simulator preserves the cache provenance invariant query by query. -/
theorem preImpl_preservesInv (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂) :
    QueryImpl.PreservesInv
      (simImpl (K := K) (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ none false)) preInv := by
  intro t s hs z hz
  rcases t with (u | x) | ⟨β, c⟩
  · change z ∈ support ((StateT.lift (liftM (query (spec := unifSpec) u : ProbComp _)) :
        StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp _).run s) at hz
    simp only [StateT.run_lift, support_bind, Set.mem_iUnion,
      support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨v, _, hz⟩ := hz
    subst z
    exact hs
  · change z ∈ support ((directRO (S := unifSpec) (K := K) x).run s) at hz
    simp only [directRO, StateT.run_bind, StateT.run_modify, support_bind,
      Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨r, hr, hz⟩ := hz
    subst r
    apply preInv_roQuery x { s with dq := (x.2.2.2.1, x.2.2.2.2.2) :: s.dq }
      hs.1 (by
        intro y hy
        rcases hs.2 y hy with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h)
      (Or.inl (List.mem_cons_self ..)) hz
  · change z ∈ support ((decapsQ (S := unifSpec) (K := K)
        (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ none false) β c).run s) at hz
    simp only [decapsQ, realCfg, Option.isNone_none, ↓reduceIte,
      reduceCtorEq, Bool.false_eq_true, false_and, StateT.run_bind,
      StateT.run_modify, support_bind, Set.mem_iUnion, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨i, hi, j, hj, k, hk, hz⟩ := hz
    subst i
    simp only [StateT.run_lift, support_bind, Set.mem_iUnion,
      support_pure, Set.mem_singleton_iff] at hj hk
    obtain ⟨v₁, _, hj⟩ := hj
    subst j
    obtain ⟨v₂, _, hk⟩ := hk
    subst k
    dsimp at hz
    cases v₁ <;> cases v₂
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨hs.1, fun x hx => (hs.2 x hx).elim
        (fun h => Or.inl h) (fun h => Or.inr (List.mem_cons_of_mem _ h))⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨hs.1, fun x hx => (hs.2 x hx).elim
        (fun h => Or.inl h) (fun h => Or.inr (List.mem_cons_of_mem _ h))⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨hs.1, fun x hx => (hs.2 x hx).elim
        (fun h => Or.inl h) (fun h => Or.inr (List.mem_cons_of_mem _ h))⟩
    · rename_i k₁ hk₁ k₂ hk₂
      simp only [StateT.run_map, support_map, Set.mem_image] at hz
      obtain ⟨r, hr, hz⟩ := hz
      subst z
      have hstep := preInv_roQuery (K := K) (z := r)
        (p₁ (keys₁ β).2, p₂ (keys₂ β).2, c.1, c.2, k₁, k₂)
        { s with dpre := c.2 :: s.dpre } hs.1
        (fun x hx => (hs.2 x hx).elim
          (fun h => Or.inl h) (fun h => Or.inr (List.mem_cons_of_mem _ h)))
        (Or.inr (List.mem_cons_self ..))
      exact hstep hr

/-- Every reachable pre-challenge game state has cache provenance and no challenge answers. -/
theorem gamePre_support_preInv (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)
    {π : HybPre A.State PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K}
    (hπ : π ∈ support (gamePre kem₁ kem₂ p₁ p₂ A)) : preInv π.sim := by
  unfold gamePre at hπ
  simp only [support_bind, Set.mem_iUnion] at hπ
  obtain ⟨a₀, ha₀, b₀, hb₀, a₁, ha₁, b₁, hb₁, r, hr, b, hb, e₁, he₁, e₂, he₂,
    hπ⟩ := hπ
  simp only [support_pure, Set.mem_singleton_iff] at hπ
  subst π
  exact OracleComp.simulateQ_run_preservesInv
    (simImpl (K := K) (realCfg kem₁ kem₂ p₁ p₂
      (fun β => if β then a₁ else a₀) (fun β => if β then b₁ else b₀) none false))
    preInv (preImpl_preservesInv kem₁ kem₂ p₁ p₂
      (fun β => if β then a₁ else a₀) (fun β => if β then b₁ else b₀))
    (A.preChallenge (a₀.1, b₀.1) (a₁.1, b₁.1)) SimState.init preInv_init r hr

/-- A direct combiner query at either target key immediately makes the hop bad. -/
theorem directRO_target_bad (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂) (d₂ : SK₂ → C₂ → K₂)
    (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (hx : ctx.target d₂ x)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K)
    {z : K × SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K}
    (hz : z ∈ support ((directRO (S := unifSpec) (K := K) x).run s)) :
    ctx.badS p₁ p₂ d₂ z.2 := by
  simp only [directRO, StateT.run_bind, StateT.run_modify, support_bind,
    Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨r, hr, hz⟩ := hz
  subst r
  change z ∈ support ((roQuery (S := unifSpec) (K := K) x).run
    { s with dq := (x.2.2.2.1, x.2.2.2.2.2) :: s.dq }) at hz
  change z ∈ support ((fun r => (r.1, { { s with dq := (x.2.2.2.1, x.2.2.2.2.2) :: s.dq }
    with comb := r.2 })) <$>
    ((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle x).run s.comb) at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨r, hr, hz⟩ := hz
  subst z
  exact Or.inr (Or.inr (Or.inr
    ⟨(x.2.2.2.1, x.2.2.2.2.2), List.mem_cons_self, hx.1, hx.2⟩))

/-- A direct query outside the target set does not create a new bad event. -/
theorem directRO_nonTarget_bad_iff (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂) (d₂ : SK₂ → C₂ → K₂)
    (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (hx : ¬ ctx.target d₂ x)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K)
    {z : K × SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K}
    (hz : z ∈ support ((directRO (S := unifSpec) (K := K) x).run s)) :
    ctx.badS p₁ p₂ d₂ z.2 ↔ ctx.badS p₁ p₂ d₂ s := by
  simp only [directRO, StateT.run_bind, StateT.run_modify, support_bind,
    Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨r, hr, hz⟩ := hz
  subst r
  change z ∈ support ((fun r => (r.1, { { s with dq := (x.2.2.2.1, x.2.2.2.2.2) :: s.dq }
    with comb := r.2 })) <$>
    ((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle x).run s.comb) at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨r, _, hz⟩ := hz
  subst z
  unfold HopCtx.badS
  constructor
  · rintro (hk | hp | hd | ⟨e, he, hc, hk₂⟩)
    · exact Or.inl hk
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hd))
    · rcases List.mem_cons.mp he with he | he
      · subst e
        exact False.elim (hx ⟨hc, hk₂⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨e, he, hc, hk₂⟩))
  · rintro (hk | hp | hd | ⟨e, he, hc, hk₂⟩)
    · exact Or.inl hk
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hd))
    · exact Or.inr (Or.inr (Or.inr ⟨e, List.mem_cons_of_mem _ he, hc, hk₂⟩))

/-- A direct non-target query preserves absence of all target cache entries. -/
theorem directRO_nonTarget_noTarget (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (d₂ : SK₂ → C₂ → K₂) (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂)
    (hx : ¬ ctx.target d₂ x) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K)
    (hs : ctx.noTarget d₂ s)
    {z : K × SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K}
    (hz : z ∈ support ((directRO (S := unifSpec) (K := K) x).run s)) :
    ctx.noTarget d₂ z.2 := by
  simp only [directRO, StateT.run_bind, StateT.run_modify, support_bind,
    Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨r, hr, hz⟩ := hz
  subst r
  change z ∈ support ((fun r => (r.1, { { s with dq := (x.2.2.2.1, x.2.2.2.2.2) :: s.dq }
    with comb := r.2 })) <$>
    ((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle x).run s.comb) at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨r, hr, hz⟩ := hz
  subst z
  rw [randomOracle.run_eq] at hr
  cases hc : s.comb x with
  | some v =>
    simp only [hc, support_pure, Set.mem_singleton_iff] at hr
    subst r
    exact hs
  | none =>
    simp only [hc, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨v, _, hr⟩ := hr
    subst r
    intro y hy
    have hxy : y ≠ x := fun heq => hx (heq ▸ hy)
    rw [QueryCache.cacheQuery_of_ne s.comb v hxy]
    exact hs y hy

omit [SampleableType K] in
/-- Away from the challenge and linked targets, a direct combiner-cache write commutes
with the state merge. -/
theorem HopCtx.merge_cacheQuery_nonTarget (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K)
    (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (v : K)
    (hgood : ¬ ctx.badS p₁ p₂ d₂ s) (hx : ¬ ctx.target d₂ x) :
    (ctx.merge p₁ p₂ d₁ d₂ {s with comb := s.comb.cacheQuery x v}).comb =
      (ctx.merge p₁ p₂ d₁ d₂ s).comb.cacheQuery x v := by
  have hcorrect : d₂ (ctx.keys₂ ctx.b).2 ctx.c₂s = ctx.k₂s := by
    by_contra hn
    exact hgood (Or.inr (Or.inr (Or.inl hn)))
  have hlinked (β : Bool) (y : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂)
      (hl : ctx.linked d₁ d₂ β y) : ctx.target d₂ y := by
    refine ⟨hl.1, ?_⟩
    by_cases hb : β = ctx.b
    · left
      rw [hl.2.2, hb]
      exact hcorrect
    · right
      have hβ : β = !ctx.b := by
        cases h : ctx.b <;> cases β
        · exact False.elim (hb h.symm)
        · simp only [Bool.not_false]
        · simp only [Bool.not_true]
        · exact False.elim (hb h.symm)
      rw [hl.2.2, hβ]
      rfl
  have hpt : x ≠ ctx.kPt p₁ p₂ := by
    intro heq
    apply hx
    rw [heq]
    exact ⟨rfl, Or.inl rfl⟩
  apply QueryCache.ext
  intro y
  by_cases hy : y = x
  · subst y
    rw [QueryCache.cacheQuery_self]
    change (if x = ctx.kPt p₁ p₂ then some ctx.kStar else
      match ctx.slotOf p₁ p₂ x with
      | some β => if ctx.linked d₁ d₂ β x then
          (s.chal (β, x.2.2.1)).or ((s.comb.cacheQuery x v) x)
        else (s.comb.cacheQuery x v) x
      | none => (s.comb.cacheQuery x v) x) = some v
    rw [ite_eq_right hpt, QueryCache.cacheQuery_self]
    split
    · split
      · rename_i β _ hl
        exact False.elim (hx (hlinked β x hl))
      · rfl
    · rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    change (if y = ctx.kPt p₁ p₂ then some ctx.kStar else
      match ctx.slotOf p₁ p₂ y with
      | some β => if ctx.linked d₁ d₂ β y then
          (s.chal (β, y.2.2.1)).or ((s.comb.cacheQuery x v) y)
        else (s.comb.cacheQuery x v) y
      | none => (s.comb.cacheQuery x v) y) = _
    rw [QueryCache.cacheQuery_of_ne _ _ hy]
    rfl

section decapsulationCases
variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}
variable [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

omit [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁] [SampleableType K] in
/-- An accepting first-leg decapsulation at the challenge's second ciphertext identifies
a non-challenge target point in the combiner cache. -/
theorem HopCtx.acceptPoint_properties
    (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (β : Bool) (c₁ : C₁) (k₁ : K₁)
    (hc : c₁ ≠ ctx.c₁s)
    (ha : d₁ (ctx.keys₁ β).2 c₁ = some k₁)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (hgood : ¬ ctx.badS p₁ p₂ d₂ s) :
    let x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂ :=
      ((ctx.pkPair p₁ p₂ β).1, (ctx.pkPair p₁ p₂ β).2,
        c₁, ctx.c₂s, k₁, d₂ (ctx.keys₂ β).2 ctx.c₂s)
    x ≠ ctx.kPt p₁ p₂ ∧ ctx.target d₂ x ∧
      ctx.slotOf p₁ p₂ x = some β ∧ ctx.linked d₁ d₂ β x := by
  intro x
  have hdistinct : ctx.pkPair p₁ p₂ false ≠ ctx.pkPair p₁ p₂ true := by
    intro heq
    exact hgood (Or.inl heq)
  have hcorrect : d₂ (ctx.keys₂ ctx.b).2 ctx.c₂s = ctx.k₂s := by
    by_contra hn
    exact hgood (Or.inr (Or.inr (Or.inl hn)))
  have hkey : d₂ (ctx.keys₂ β).2 ctx.c₂s = ctx.k₂s ∨
      d₂ (ctx.keys₂ β).2 ctx.c₂s = ctx.kOther d₂ := by
    by_cases hb : β = ctx.b
    · left
      rw [hb]
      exact hcorrect
    · right
      have hβ : β = !ctx.b := by
        cases β <;> cases hctx : ctx.b
        · exact False.elim (hb hctx.symm)
        · rfl
        · rfl
        · exact False.elim (hb hctx.symm)
      rw [hβ]
      rfl
  refine ⟨?_, ⟨rfl, hkey⟩, ?_, ⟨rfl, ha, rfl⟩⟩
  · intro heq
    exact hc (congrArg (fun y : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂ => y.2.2.1) heq)
  · unfold HopCtx.slotOf
    dsimp only [x]
    by_cases hb : β = true
    · subst β
      exact ite_eq_left rfl
    · have hβ : β = false := by
        cases β
        · rfl
        · exact False.elim (hb rfl)
      subst β
      rw [ite_eq_right hdistinct, ite_eq_left rfl]


omit [SampleableType K] in
/-- At an accepting linked point, merging reads precisely the fresh answer. -/
theorem HopCtx.merge_acceptPoint
    (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (β : Bool) (c₁ : C₁) (k₁ : K₁) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K)
    (hc : c₁ ≠ ctx.c₁s) (ha : d₁ (ctx.keys₁ β).2 c₁ = some k₁)
    (hgood : ¬ ctx.badS p₁ p₂ d₂ s) (hnone : ctx.noTarget d₂ s) :
    let x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂ :=
      ((ctx.pkPair p₁ p₂ β).1, (ctx.pkPair p₁ p₂ β).2,
        c₁, ctx.c₂s, k₁, d₂ (ctx.keys₂ β).2 ctx.c₂s)
    (ctx.merge p₁ p₂ d₁ d₂ s).comb x = s.chal (β, c₁) := by
  intro x
  have hp := ctx.acceptPoint_properties p₁ p₂ d₁ d₂ β c₁ k₁ hc ha s hgood
  rcases hp with ⟨hne, ht, hs, hl⟩
  have hcache := hnone x ht
  change (if x = ctx.kPt p₁ p₂ then some ctx.kStar else
    match ctx.slotOf p₁ p₂ x with
    | some j => if ctx.linked d₁ d₂ j x then (s.chal (j, x.2.2.1)).or (s.comb x)
        else s.comb x
    | none => s.comb x) = _
  rw [ite_eq_right hne, hs]
  change (if ctx.linked d₁ d₂ β x then (s.chal (β, x.2.2.1)).or (s.comb x)
    else s.comb x) = _
  rw [ite_eq_left hl, hcache]
  simp only [Option.or_none]
  rfl

omit [SampleableType K] in
/-- A fresh accepting answer updates precisely one point of the merged combiner table.
The non-bad key-pair inequality makes `slotOf` unambiguous: without it a point of slot
`false` could alias slot `true`, whose challenge answer need not be the same. -/
theorem HopCtx.merge_acceptPoint_update
    (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (β : Bool) (c₁ : C₁) (k₁ : K₁) (v : K)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K)
    (hc : c₁ ≠ ctx.c₁s) (ha : d₁ (ctx.keys₁ β).2 c₁ = some k₁)
    (hgood : ¬ ctx.badS p₁ p₂ d₂ s) (hnone : ctx.noTarget d₂ s)
    (hempty : s.chal (β, c₁) = none) :
    let x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂ :=
      ((ctx.pkPair p₁ p₂ β).1, (ctx.pkPair p₁ p₂ β).2,
        c₁, ctx.c₂s, k₁, d₂ (ctx.keys₂ β).2 ctx.c₂s)
    (ctx.merge p₁ p₂ d₁ d₂
      { s with chal := Function.update s.chal (β, c₁) (some v) }).comb =
      (ctx.merge p₁ p₂ d₁ d₂ s).comb.cacheQuery x v := by
  intro x
  obtain ⟨hxpt, htarget, hslot, hlinked⟩ :=
    ctx.acceptPoint_properties p₁ p₂ d₁ d₂ β c₁ k₁ hc ha s hgood
  have hbase : (ctx.merge p₁ p₂ d₁ d₂ s).comb x = none := by
    rw [ctx.merge_acceptPoint p₁ p₂ d₁ d₂ β c₁ k₁ s hc ha hgood hnone]
    exact hempty
  apply QueryCache.ext
  intro y
  by_cases hy : y = x
  · subst y
    rw [QueryCache.cacheQuery_self]
    change (if x = ctx.kPt p₁ p₂ then some ctx.kStar else
      match ctx.slotOf p₁ p₂ x with
      | some j => if ctx.linked d₁ d₂ j x then
          ((Function.update s.chal (β, c₁) (some v)) (j, x.2.2.1)).or (s.comb x)
        else s.comb x
      | none => s.comb x) = some v
    rw [ite_eq_right hxpt, hslot]
    change (if ctx.linked d₁ d₂ β x then
      (Function.update s.chal (β, c₁) (some v) (β, x.2.2.1)).or (s.comb x)
      else s.comb x) = some v
    rw [ite_eq_left hlinked]
    simp only [hnone x htarget, Option.or_none]
    change Function.update s.chal (β, c₁) (some v) (β, c₁) = some v
    exact Function.update_self ..
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    change (if y = ctx.kPt p₁ p₂ then some ctx.kStar else
      match ctx.slotOf p₁ p₂ y with
      | some j => if ctx.linked d₁ d₂ j y then
          ((Function.update s.chal (β, c₁) (some v)) (j, y.2.2.1)).or (s.comb y)
        else s.comb y
      | none => s.comb y) =
      (if y = ctx.kPt p₁ p₂ then some ctx.kStar else
      match ctx.slotOf p₁ p₂ y with
      | some j => if ctx.linked d₁ d₂ j y then
          (s.chal (j, y.2.2.1)).or (s.comb y) else s.comb y
      | none => s.comb y)
    by_cases hpt : y = ctx.kPt p₁ p₂
    · simp only [hpt, ↓reduceIte]
    · simp only [hpt, ↓reduceIte]
      split
      · rename_i j hs
        split
        · rename_i hl
          have hindex : (j, y.2.2.1) ≠ (β, c₁) := by
            intro heq
            have hj : j = β := congrArg Prod.fst heq
            have hcy : y.2.2.1 = c₁ := congrArg Prod.snd heq
            subst j
            have hpk : (y.1, y.2.1) = ctx.pkPair p₁ p₂ β := by
              unfold HopCtx.slotOf at hs
              split at hs
              · rename_i hp
                have hjtrue : β = true := (Option.some.inj hs).symm
                rw [hjtrue]
                exact hp
              · rename_i hn
                split at hs
                · rename_i hp
                  have hjfalse : β = false := (Option.some.inj hs).symm
                  rw [hjfalse]
                  exact hp
                · cases hs
            have hk₁ : y.2.2.2.2.1 = k₁ := by
              have ha' := hl.2.1
              rw [hcy, ha] at ha'
              exact Option.some.inj ha'.symm
            apply hy
            apply Prod.ext
            · exact congrArg (fun z : PK₁ × PK₂ => z.1) hpk
            apply Prod.ext
            · exact congrArg (fun z : PK₁ × PK₂ => z.2) hpk
            apply Prod.ext
            · exact hcy
            apply Prod.ext
            · exact hl.1
            apply Prod.ext
            · exact hk₁
            · exact hl.2.2
          rw [Function.update_of_ne hindex]
        · rfl
      · rfl

/-- Both post-challenge handlers reject the exact challenge ciphertext without touching state. -/
theorem decapsQ_challenge_run (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂)
    (cStar : C₁ × C₂) (fresh β : Bool)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (decapsQ (K := K) (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ (some cStar) fresh)
      β cStar).run s = pure (none, s) := by
  simp only [decapsQ, realCfg, Option.isNone_some, Bool.false_eq_true,
    ↓reduceIte, StateT.run_pure]

/-- The challenge-ciphertext query respects the merged-state correspondence exactly. -/
theorem decapsQ_challenge_merge (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (β : Bool) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (decapsQ (K := K)
      (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂ (some (ctx.c₁s, ctx.c₂s)) false)
      β (ctx.c₁s, ctx.c₂s)).run (ctx.merge p₁ p₂ d₁ d₂ s) =
    (fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
      (decapsQ (K := K)
        (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂ (some (ctx.c₁s, ctx.c₂s)) true)
        β (ctx.c₁s, ctx.c₂s)).run s := by
  rw [decapsQ_challenge_run, decapsQ_challenge_run]
  rfl

/-- A fresh-world query with the challenge's second ciphertext and a rejecting first leg
does not sample a challenge answer or change the state. -/
theorem decapsQ_fresh_reject_run (kem₁ : KEM PK₁ SK₁ C₁ K₁)
    (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂)
    (cStar : C₁ × C₂) (β : Bool) (c₁ : C₁)
    (hc : c₁ ≠ cStar.1)
    (d₁ : SK₁ → C₁ → Option K₁) (hd₁ : DecapsFn kem₁ d₁)
    (hreject : d₁ (keys₁ β).2 c₁ = none)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (decapsQ (K := K) (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂
      (some cStar) true) β (c₁, cStar.2)).run s = pure (none, s) := by
  have hne : (some cStar : Option (C₁ × C₂)) ≠ some (c₁, cStar.2) := by
    intro heq
    exact hc (congrArg Prod.fst (Option.some.inj heq).symm)
  simp only [decapsQ, realCfg, Option.isNone_some, Bool.false_eq_true,
    ↓reduceIte, hne, Option.map_some, true_and, StateT.run_bind,
    StateT.run_lift]
  rw [hd₁, hreject]
  simp only [pure_bind, StateT.run_pure]

/-- A rejecting first-leg decapsulation at the challenge's second ciphertext leaves the real
world unchanged as well. -/
theorem decapsQ_real_reject_run (kem₁ : KEM PK₁ SK₁ C₁ K₁)
    (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂)
    (cStar : C₁ × C₂) (β : Bool) (c₁ : C₁)
    (hc : c₁ ≠ cStar.1)
    (d₁ : SK₁ → C₁ → Option K₁) (hd₁ : DecapsFn kem₁ d₁)
    (d₂ : SK₂ → C₂ → K₂) (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (hreject : d₁ (keys₁ β).2 c₁ = none)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (decapsQ (K := K) (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂
      (some cStar) false) β (c₁, cStar.2)).run s = pure (none, s) := by
  have hne : (some cStar : Option (C₁ × C₂)) ≠ some (c₁, cStar.2) := by
    intro heq
    exact hc (congrArg Prod.fst (Option.some.inj heq).symm)
  simp only [decapsQ, realCfg, Option.isNone_some, Bool.false_eq_true,
    ↓reduceIte, hne, false_and, StateT.run_bind, StateT.run_lift]
  rw [hd₁, hd₂, hreject]
  simp only [pure_bind, StateT.run_pure]

/-- Rejecting the first leg gives exactly corresponding outputs in the two worlds. -/
theorem decapsQ_reject_merge (kem₁ : KEM PK₁ SK₁ C₁ K₁)
    (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (hd₁ : DecapsFn kem₁ d₁) (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (β : Bool) (c₁ : C₁)
    (hc : c₁ ≠ ctx.c₁s) (hreject : d₁ (ctx.keys₁ β).2 c₁ = none)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (decapsQ (K := K)
      (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂ (some (ctx.c₁s, ctx.c₂s)) false)
      β (c₁, ctx.c₂s)).run (ctx.merge p₁ p₂ d₁ d₂ s) =
    (fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
      (decapsQ (K := K)
        (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂ (some (ctx.c₁s, ctx.c₂s)) true)
        β (c₁, ctx.c₂s)).run s := by
  rw [decapsQ_real_reject_run kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
    (ctx.c₁s, ctx.c₂s) β c₁ hc d₁ hd₁ d₂ hd₂ hreject,
    decapsQ_fresh_reject_run kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
    (ctx.c₁s, ctx.c₂s) β c₁ hc d₁ hd₁ hreject]
  rfl

omit [SampleableType K] in
/-- Uniform-oracle queries leave the simulator state unchanged, so they commute with merging. -/
theorem uniformQuery_merge (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (u : unifSpec.Domain) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
      (StateT.lift (liftM (query (spec := unifSpec) u : ProbComp _)) :
        StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp _).run s =
      (StateT.lift (liftM (query (spec := unifSpec) u : ProbComp _)) :
        StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp _).run
          (ctx.merge p₁ p₂ d₁ d₂ s) := by
  simp only [StateT.run_lift, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  rfl

end decapsulationCases

end prePhase
end PqStealth.KEM

namespace PqStealth.KEM

section domination
variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}
variable [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

/-- A pointwise equality of the two step programs, or an exclusively bad left step,
implies domination without forcing equality of the whole handler. -/
theorem dominated_of_eq_or_bad {ι : Type} {spec : OracleSpec ι}
    {σ₁ σ₂ : Type} (impl₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (f : σ₁ → σ₂) (inv bad : σ₁ → Prop)
    (h : ∀ t s, inv s → ¬ bad s →
      ((fun z => (z.1, f z.2)) <$> (impl₁ t).run s =
        (impl₂ t).run (f s)) ∨
      ∀ z ∈ support ((impl₁ t).run s), bad z.2) :
    QueryImpl.DominatedUntilBad impl₁ impl₂ f inv bad := by
  apply QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad
  intro t s hs hb
  rcases h t s hs hb with heq | hbad
  · rw [heq]
    exact Or.inl (EvalDistEq.refl _)
  · exact Or.inr hbad

/-- Uniform and exact-challenge queries have equal merged step programs. -/
theorem domination_uniform_or_challenge
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (∀ u : unifSpec.Domain,
      (fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
        (simImpl (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
          (some (ctx.c₁s, ctx.c₂s)) true) (Sum.inl (Sum.inl u))).run s =
      (simImpl (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
          (some (ctx.c₁s, ctx.c₂s)) false) (Sum.inl (Sum.inl u))).run
        (ctx.merge p₁ p₂ d₁ d₂ s)) ∧
    (∀ β : Bool,
      (fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
        (simImpl (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
          (some (ctx.c₁s, ctx.c₂s)) true) (Sum.inr (β, (ctx.c₁s, ctx.c₂s)))).run s =
      (simImpl (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
          (some (ctx.c₁s, ctx.c₂s)) false) (Sum.inr (β, (ctx.c₁s, ctx.c₂s)))).run
        (ctx.merge p₁ p₂ d₁ d₂ s)) := by
  constructor
  · intro u
    change (fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
      (StateT.lift (liftM (query (spec := unifSpec) u : ProbComp _)) :
        StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp _).run s = _
    exact uniformQuery_merge ctx p₁ p₂ d₁ d₂ u s
  · intro β
    change (fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
      (decapsQ (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
        (some (ctx.c₁s, ctx.c₂s)) true) β (ctx.c₁s, ctx.c₂s)).run s = _
    exact (decapsQ_challenge_merge kem₁ kem₂ p₁ p₂ ctx d₁ d₂ β s).symm

/-- A rejecting first-leg query at the challenge's second ciphertext has equal merged steps. -/
theorem domination_reject
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (hd₁ : DecapsFn kem₁ d₁) (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (β : Bool) (c₁ : C₁) (hc : c₁ ≠ ctx.c₁s)
    (hr : d₁ (ctx.keys₁ β).2 c₁ = none)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
      (simImpl (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
        (some (ctx.c₁s, ctx.c₂s)) true) (Sum.inr (β, (c₁, ctx.c₂s)))).run s =
    (simImpl (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
        (some (ctx.c₁s, ctx.c₂s)) false) (Sum.inr (β, (c₁, ctx.c₂s)))).run
      (ctx.merge p₁ p₂ d₁ d₂ s) := by
  change (fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
    (decapsQ (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
      (some (ctx.c₁s, ctx.c₂s)) true) β (c₁, ctx.c₂s)).run s = _
  exact (decapsQ_reject_merge kem₁ kem₂ p₁ p₂ ctx d₁ d₂ hd₁ hd₂ β c₁ hc hr s).symm

/-- A direct query either records a target hit or commutes with the merged cache. -/
theorem domination_direct
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K)
    (hs : ctx.inv p₁ p₂ d₂ s) (hb : ¬ ctx.badS p₁ p₂ d₂ s) :
    ((fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
      (directRO (S := unifSpec) (K := K) x).run s =
      (directRO (S := unifSpec) (K := K) x).run (ctx.merge p₁ p₂ d₁ d₂ s)) ∨
    ∀ z ∈ support ((directRO (S := unifSpec) (K := K) x).run s),
      ctx.badS p₁ p₂ d₂ z.2 := by
  by_cases hx : ctx.target d₂ x
  · exact Or.inr (fun z hz => directRO_target_bad ctx p₁ p₂ d₂ x hx s hz)
  · left
    have hcache : (ctx.merge p₁ p₂ d₁ d₂ s).comb x = s.comb x := by
      change (if x = ctx.kPt p₁ p₂ then some ctx.kStar else
        match ctx.slotOf p₁ p₂ x with
        | some β => if ctx.linked d₁ d₂ β x then
            (s.chal (β, x.2.2.1)).or (s.comb x) else s.comb x
        | none => s.comb x) = s.comb x
      have hpt : x ≠ ctx.kPt p₁ p₂ := by
        intro heq
        exact hx (heq ▸ ⟨rfl, Or.inl rfl⟩)
      rw [ite_eq_right hpt]
      split
      · split
        · rename_i β _ hl
          have hcorrect : d₂ (ctx.keys₂ ctx.b).2 ctx.c₂s = ctx.k₂s := by
            by_contra hn
            exact hb (Or.inr (Or.inr (Or.inl hn)))
          have ht : ctx.target d₂ x := by
            refine ⟨hl.1, ?_⟩
            by_cases hβ : β = ctx.b
            · left
              rw [hl.2.2, hβ]
              exact hcorrect
            · right
              have heq : β = !ctx.b := by
                cases h : ctx.b <;> cases β
                · exact False.elim (hβ h.symm)
                · rfl
                · rfl
                · exact False.elim (hβ h.symm)
              rw [hl.2.2, heq]
              rfl
          exact False.elim (hx ht)
        · rfl
      · rfl
    simp only [directRO, StateT.run_bind, StateT.run_modify, pure_bind]
    change (fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
      (roQuery (S := unifSpec) (K := K) x).run
        { s with dq := (x.2.2.2.1, x.2.2.2.2.2) :: s.dq } =
      (roQuery (S := unifSpec) (K := K) x).run
        { ctx.merge p₁ p₂ d₁ d₂ s with
          dq := (x.2.2.2.1, x.2.2.2.2.2) :: (ctx.merge p₁ p₂ d₁ d₂ s).dq }
    simp only [roQuery, StateT.run_mk, Functor.map_map]
    change (fun r => (r.1, ctx.merge p₁ p₂ d₁ d₂
      { { s with dq := (x.2.2.2.1, x.2.2.2.2.2) :: s.dq } with comb := r.2 })) <$>
      ((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle x).run s.comb =
      (fun r => (r.1, { ctx.merge p₁ p₂ d₁ d₂
        { s with dq := (x.2.2.2.1, x.2.2.2.2.2) :: s.dq } with comb := r.2 })) <$>
      ((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle x).run
        (ctx.merge p₁ p₂ d₁ d₂ s).comb
    conv_rhs => rw [randomOracle.run_eq, hcache]
    conv_lhs => rw [randomOracle.run_eq]
    cases hc : s.comb x with
    | some v =>
      simp only [map_pure]
      rfl
    | none =>
      simp only [map_bind, map_pure]
      apply bind_congr
      intro v
      congr 1
      apply Prod.ext
      · rfl
      · have hcomb := HopCtx.merge_cacheQuery_nonTarget ctx p₁ p₂ d₁ d₂ s x v hb hx
        cases s with
        | mk comb chal dq dpre =>
          change SimState.mk
            (ctx.merge p₁ p₂ d₁ d₂
              (SimState.mk (comb.cacheQuery x v) chal
                ((x.2.2.2.1, x.2.2.2.2.2) :: dq) dpre)).comb
            (fun _ => none) ((x.2.2.2.1, x.2.2.2.2.2) :: dq) dpre =
            SimState.mk
              ((ctx.merge p₁ p₂ d₁ d₂ (SimState.mk comb chal dq dpre)).comb.cacheQuery x v)
              (fun _ => none) ((x.2.2.2.1, x.2.2.2.2.2) :: dq) dpre
          exact congrArg (fun c => SimState.mk c (fun _ => none)
            ((x.2.2.2.1, x.2.2.2.2.2) :: dq) dpre) hcomb

/-- Assembles domination from the accepting/non-challenge decapsulation cases; the direct,
uniform, challenge-rejection, and first-leg-rejection cases are discharged here. -/
theorem domination_of_remaining_cases
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (ctx : HopCtx PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (hd₁ : DecapsFn kem₁ d₁) (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (hDecOther : ∀ β c s, c.2 ≠ ctx.c₂s →
      ctx.inv p₁ p₂ d₂ s → ¬ ctx.badS p₁ p₂ d₂ s →
      (fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
        (decapsQ (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
          (some (ctx.c₁s, ctx.c₂s)) true) β c).run s =
        (decapsQ (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
          (some (ctx.c₁s, ctx.c₂s)) false) β c).run
          (ctx.merge p₁ p₂ d₁ d₂ s))
    (hDecAccept : ∀ β c₁ k₁ s, c₁ ≠ ctx.c₁s →
      d₁ (ctx.keys₁ β).2 c₁ = some k₁ →
      ctx.inv p₁ p₂ d₂ s → ¬ ctx.badS p₁ p₂ d₂ s →
      (fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
        (decapsQ (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
          (some (ctx.c₁s, ctx.c₂s)) true) β (c₁, ctx.c₂s)).run s =
        (decapsQ (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
          (some (ctx.c₁s, ctx.c₂s)) false) β (c₁, ctx.c₂s)).run
          (ctx.merge p₁ p₂ d₁ d₂ s)) :
    QueryImpl.DominatedUntilBad
      (simImpl (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
        (some (ctx.c₁s, ctx.c₂s)) true))
      (simImpl (K := K) (realCfg kem₁ kem₂ p₁ p₂ ctx.keys₁ ctx.keys₂
        (some (ctx.c₁s, ctx.c₂s)) false))
      (ctx.merge p₁ p₂ d₁ d₂) (ctx.inv p₁ p₂ d₂) (ctx.badS p₁ p₂ d₂) := by
  apply dominated_of_eq_or_bad
  intro t s hs hb
  rcases t with (u | x) | ⟨β, c⟩
  · exact Or.inl ((domination_uniform_or_challenge kem₁ kem₂ p₁ p₂ ctx d₁ d₂ s).1 u)
  · change ((fun z => (z.1, ctx.merge p₁ p₂ d₁ d₂ z.2)) <$>
        (directRO (S := unifSpec) (K := K) x).run s = _) ∨ _
    exact domination_direct p₁ p₂ ctx d₁ d₂ x s hs hb
  · by_cases hc : c = (ctx.c₁s, ctx.c₂s)
    · subst c
      exact Or.inl ((domination_uniform_or_challenge kem₁ kem₂ p₁ p₂ ctx d₁ d₂ s).2 β)
    · by_cases h₂ : c.2 = ctx.c₂s
      · have h₁ : c.1 ≠ ctx.c₁s := by
          intro heq
          exact hc (Prod.ext heq h₂)
        obtain ⟨c₁, c₂⟩ := c
        dsimp only at h₂ h₁ hc ⊢
        subst c₂
        cases hd : d₁ (ctx.keys₁ β).2 c₁ with
        | none =>
          exact Or.inl (domination_reject kem₁ kem₂ p₁ p₂ ctx d₁ d₂
            hd₁ hd₂ β c₁ h₁ hd s)
        | some k₁ =>
          exact Or.inl (hDecAccept β c₁ k₁ s h₁ hd hs hb)
      · exact Or.inl (hDecOther β c s h₂ hs hb)

end domination
end PqStealth.KEM
