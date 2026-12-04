import PqStealth.KEMAnonymity

/-!
# Parallel hybrid KEMs

A hybrid KEM runs two component KEMs independently and combines their shared
secrets with both public keys and both ciphertexts. Supplying the public-key
reconstruction functions lets decapsulation feed the same bindings to the
combiner without carrying public keys in the ciphertext.
-/

open OracleComp OracleSpec

namespace PqStealth

namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}

/-- A component KEM's secret key reconstructs the public key it was generated
with. ERC-8441 uses this for `viewing_ec ↦ viewing_pk_ec` and `(d, z) ↦ ek`. -/
def PublicKeyBound (kem : KEM PK₁ SK₁ C₁ K₁) (publicOfSecret : SK₁ → PK₁) : Prop :=
  ∀ pk sk, (pk, sk) ∈ support kem.keygen → publicOfSecret sk = pk

/-- Every reachable decapsulation of an honestly generated component ciphertext
returns the component's encapsulated secret. This is only honest-key,
honest-ciphertext correctness: it says nothing about adversarial ciphertexts
or implicit rejection. -/
def CorrectOnSupport (kem : KEM PK₁ SK₁ C₁ K₁) : Prop :=
  ∀ pk sk, (pk, sk) ∈ support kem.keygen →
    ∀ c k, (c, k) ∈ support (kem.encaps pk) →
      ∀ kOpt, kOpt ∈ support (kem.decaps sk c) → kOpt = some k

/-- Perfect correctness yields the support-level formulation needed to compose
independent KEMs. -/
theorem correctOnSupport_of_perfectlyCorrect [DecidableEq K₁]
    (kem : KEM PK₁ SK₁ C₁ K₁) (hkem : kem.PerfectlyCorrect ProbCompRuntime.probComp) :
    kem.CorrectOnSupport := by
  intro pk sk hks c k hck kOpt hkOpt
  have hfor : ∀ x ∈ support kem.correctnessExperiment, x = true := by
    have hpr : Pr{let x ← kem.correctnessExperiment}[x = true] = 1 := by
      rw [prEvent_eq_evalDist_singleton]
      exact hkem
    exact (OracleComp.prEvent_eq_one_iff (mx := kem.correctnessExperiment)
      (p := fun x => x = true)).mp hpr
  have hmem : decide (kOpt = some k) ∈ support kem.correctnessExperiment := by
    simp only [KEMScheme.correctnessExperiment, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff, decide_eq_decide, exists_prop, Prod.exists]
    exact ⟨pk, sk, hks, c, k, hck, kOpt, hkOpt, Iff.rfl⟩
  have hd : decide (kOpt = some k) = true := hfor (decide (kOpt = some k)) hmem
  simpa only [decide_eq_true_eq] using hd

/-- Parallel composition of two KEMs. The first KEM is the ECDH component and
the second is the ML-KEM component; the combiner order is `(ecdhPublic,
kemPublic, epk, ct, ss_ec, ss_pq)`. This is exactly the input list ERC-8441
binds into its domain-separated hash. -/
def parallel (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (publicOfSecret₁ : SK₁ → PK₁) (publicOfSecret₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) :
    KEM (PK₁ × PK₂) (SK₁ × SK₂) (C₁ × C₂) K where
  keygen := do
    let ks₁ ← kem₁.keygen
    let ks₂ ← kem₂.keygen
    pure ((ks₁.1, ks₂.1), (ks₁.2, ks₂.2))
  encaps := fun pk => do
    let ck₁ ← kem₁.encaps pk.1
    let ck₂ ← kem₂.encaps pk.2
    pure ((ck₁.1, ck₂.1), combine pk.1 pk.2 ck₁.1 ck₂.1 ck₁.2 ck₂.2)
  decaps := fun sk c => do
    let k₁? ← kem₁.decaps sk.1 c.1
    let k₂? ← kem₂.decaps sk.2 c.2
    match k₁?, k₂? with
    | some k₁, some k₂ =>
      pure (some (combine (publicOfSecret₁ sk.1) (publicOfSecret₂ sk.2) c.1 c.2 k₁ k₂))
    | _, _ => pure none

/-- Support-level correctness composes in parallel when each component can
reconstruct its registered public key from its secret state. -/
theorem parallel_correctOnSupport
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (publicOfSecret₁ : SK₁ → PK₁) (publicOfSecret₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (hpk₁ : kem₁.PublicKeyBound publicOfSecret₁)
    (hpk₂ : kem₂.PublicKeyBound publicOfSecret₂)
    (hcorrect₁ : kem₁.CorrectOnSupport) (hcorrect₂ : kem₂.CorrectOnSupport) :
    (parallel kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ combine).CorrectOnSupport := by
  rintro ⟨pk₁, pk₂⟩ ⟨sk₁, sk₂⟩ hks ⟨c₁, c₂⟩ k kck kOpt hkOpt
  rw [parallel, support_bind] at hks
  simp only [Set.mem_iUnion] at hks
  obtain ⟨ks₁, hks₁, hks⟩ := hks
  rw [support_bind] at hks
  simp only [Set.mem_iUnion] at hks
  obtain ⟨ks₂, hks₂, hks⟩ := hks
  simp only [support_pure, Set.mem_singleton_iff] at hks
  have hpk : (ks₁.1, ks₂.1) = (pk₁, pk₂) := (congrArg Prod.fst hks).symm
  have hsk : (ks₁.2, ks₂.2) = (sk₁, sk₂) := (congrArg Prod.snd hks).symm
  have hpk₁eq : ks₁.1 = pk₁ := congrArg Prod.fst hpk
  have hpk₂eq : ks₂.1 = pk₂ := congrArg Prod.snd hpk
  have hsk₁eq : ks₁.2 = sk₁ := congrArg Prod.fst hsk
  have hsk₂eq : ks₂.2 = sk₂ := congrArg Prod.snd hsk
  have hkey₁ : (pk₁, sk₁) ∈ support kem₁.keygen := by
    simpa only [← hpk₁eq, ← hsk₁eq] using hks₁
  have hkey₂ : (pk₂, sk₂) ∈ support kem₂.keygen := by
    simpa only [← hpk₂eq, ← hsk₂eq] using hks₂
  rw [parallel, support_bind] at kck
  simp only [Set.mem_iUnion] at kck
  obtain ⟨ck₁, hck₁, kck⟩ := kck
  rw [support_bind] at kck
  simp only [Set.mem_iUnion] at kck
  obtain ⟨ck₂, hck₂, kck⟩ := kck
  simp only [support_pure, Set.mem_singleton_iff] at kck
  have hc : (ck₁.1, ck₂.1) = (c₁, c₂) := (congrArg Prod.fst kck).symm
  have hk : combine pk₁ pk₂ ck₁.1 ck₂.1 ck₁.2 ck₂.2 = k :=
    (congrArg Prod.snd kck).symm
  have hc₁ : ck₁.1 = c₁ := congrArg Prod.fst hc
  have hc₂ : ck₂.1 = c₂ := congrArg Prod.snd hc
  rw [parallel, support_bind] at hkOpt
  simp only [Set.mem_iUnion] at hkOpt
  obtain ⟨k₁Opt, hk₁Opt, hkOpt⟩ := hkOpt
  rw [support_bind] at hkOpt
  simp only [Set.mem_iUnion] at hkOpt
  obtain ⟨k₂Opt, hk₂Opt, hkOpt⟩ := hkOpt
  have hk₁ : k₁Opt = some ck₁.2 := by
    exact hcorrect₁ pk₁ sk₁ hkey₁ ck₁.1 ck₁.2 hck₁ k₁Opt
      (by simpa only [← hc₁] using hk₁Opt)
  have hk₂ : k₂Opt = some ck₂.2 := by
    exact hcorrect₂ pk₂ sk₂ hkey₂ ck₂.1 ck₂.2 hck₂ k₂Opt
      (by simpa only [← hc₂] using hk₂Opt)
  subst k₁Opt
  subst k₂Opt
  simp only [support_pure, Set.mem_singleton_iff] at hkOpt
  calc
    kOpt = some (combine (publicOfSecret₁ sk₁) (publicOfSecret₂ sk₂)
        c₁ c₂ ck₁.2 ck₂.2) := hkOpt
    _ = some (combine pk₁ pk₂ ck₁.1 ck₂.1 ck₁.2 ck₂.2) := by
      rw [hpk₁ pk₁ sk₁ hkey₁, hpk₂ pk₂ sk₂ hkey₂, hc₁, hc₂]
    _ = some k := congrArg some hk

/-- Support-level correctness implies VCVio's probability-one KEM correctness. -/
theorem perfectlyCorrect_of_correctOnSupport [DecidableEq K]
    (kem : KEM PK₁ SK₁ C₁ K) (hcorrect : kem.CorrectOnSupport) :
    kem.PerfectlyCorrect ProbCompRuntime.probComp := by
  change ProbCompRuntime.probComp.evalDist kem.correctnessExperiment {true} = 1
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton]
  refine (OracleComp.prEvent_eq_one_iff (mx := kem.correctnessExperiment)
    (p := fun x => x = true)).mpr ?_
  intro verdict hverdict
  rw [KEMScheme.correctnessExperiment, support_bind] at hverdict
  simp only [Set.mem_iUnion] at hverdict
  obtain ⟨ks, hks, hverdict⟩ := hverdict
  rw [support_bind] at hverdict
  simp only [Set.mem_iUnion] at hverdict
  obtain ⟨ck, hck, hverdict⟩ := hverdict
  rw [support_bind] at hverdict
  simp only [Set.mem_iUnion] at hverdict
  obtain ⟨kOpt, hkOpt, hverdict⟩ := hverdict
  simp only [support_pure, Set.mem_singleton_iff] at hverdict
  have hOpt : kOpt = some ck.2 :=
    hcorrect ks.1 ks.2 hks ck.1 ck.2 hck kOpt hkOpt
  simpa only [hOpt, decide_true] using hverdict

/-- Perfect correctness of both components transfers to their parallel hybrid
KEM, provided each component secret state reconstructs its registered public
key. The combiner itself needs no algebraic property for correctness: both
sides receive the same six inputs. -/
theorem parallel_perfectlyCorrect [DecidableEq K₁] [DecidableEq K₂] [DecidableEq K]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (publicOfSecret₁ : SK₁ → PK₁) (publicOfSecret₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (hpk₁ : kem₁.PublicKeyBound publicOfSecret₁)
    (hpk₂ : kem₂.PublicKeyBound publicOfSecret₂)
    (hcorrect₁ : kem₁.PerfectlyCorrect ProbCompRuntime.probComp)
    (hcorrect₂ : kem₂.PerfectlyCorrect ProbCompRuntime.probComp) :
    (parallel kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ combine).PerfectlyCorrect
      ProbCompRuntime.probComp :=
  perfectlyCorrect_of_correctOnSupport _ <|
    parallel_correctOnSupport kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ combine hpk₁ hpk₂
      (correctOnSupport_of_perfectlyCorrect kem₁ hcorrect₁)
      (correctOnSupport_of_perfectlyCorrect kem₂ hcorrect₂)

/-! ## Marginalizing a parallel hybrid onto one leg

The anonymity of `KEM.parallel` is an **AND** of its legs': both ciphertexts are
published, so a distinguisher against either leg lifts to the hybrid by ignoring
the other. These lemmas are the measure-level machinery that direction needs —
the hybrid's marginal measure on one leg is exactly that leg's own.

The three `discard_*` kernels are generic: a draw whose value the continuation
ignores contributes nothing to the output measure. `evalDist_bind_const` proves
each, but only after the dead draw has been made syntactically independent of
the live state, which is what these wrappers arrange.
-/

/-- A draw sitting between a live prefix and a suffix that ignores it vanishes. -/
theorem discard_after {α γ β : Type} [MeasurableSpace β]
    (k₁ : ProbComp α) (k₂ : ProbComp γ) (f : α → ProbComp β) :
    𝒟[do let a ← k₁; let _ ← k₂; f a] = 𝒟[do let a ← k₁; f a] := by
  refine evalDist_bind_congr' k₁ ?_
  intro a
  exact OracleComp.evalDist_bind_const k₂ (f a)

/-- Two consecutive dead draws after a live prefix vanish together. -/
theorem discard_after₂ {α γ δ β : Type} [MeasurableSpace β]
    (k₁ : ProbComp α) (k₂ : ProbComp γ) (k₃ : ProbComp δ) (f : α → ProbComp β) :
    𝒟[do let a ← k₁; let _ ← k₂; let _ ← k₃; f a] = 𝒟[do let a ← k₁; f a] := by
  have h₁ := discard_after k₁ k₂ (fun a => do let _ ← k₃; f a)
  have h₂ := discard_after k₁ k₃ f
  exact h₁.trans h₂

/-- A dead draw *depending on* the prefix vanishes entirely: the result is the
suffix's own measure, with no trace of the prefix. -/
theorem discard_dependent {α γ β : Type} [MeasurableSpace β]
    (k₁ : ProbComp α) (k₂ : α → ProbComp γ) (f : ProbComp β) :
    𝒟[do let a ← k₁; let _ ← k₂ a; f] = 𝒟[f] := by
  have h : 𝒟[do let a ← k₁; let _ ← k₂ a; f] = 𝒟[do let a ← k₁; f] := by
    refine evalDist_bind_congr' k₁ ?_
    intro a
    exact OracleComp.evalDist_bind_const (k₂ a) f
  rw [h, OracleComp.evalDist_bind_const]

/-- **The hybrid's keygen marginalizes onto leg 2.** Leg 1's key generation is an
independent draw the continuation never reads, so the output measure is exactly
`kem₂`'s keygen followed by the continuation.

This is the first layer of the AND argument: it is what makes an adversary that
ignores leg-1's ciphertext reduce to one attacking `kem₂` alone. -/
theorem parallel_keygen_snd
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    {β : Type} [MeasurableSpace β]
    (g : PK₂ → SK₂ → ProbComp β) :
    𝒟[(parallel kem₁ kem₂ pub₁ pub₂ combine).keygen >>= fun p => g p.1.2 p.2.2]
      = 𝒟[kem₂.keygen >>= fun q => g q.1 q.2] := by
  simp only [parallel, bind_assoc, pure_bind]
  rw [evalDist_bind_bind_swap kem₁.keygen kem₂.keygen]
  exact discard_after kem₂.keygen kem₁.keygen (fun q => g q.1 q.2)

/-- **The encaps layer of the AND marginal.** With leg 1's key generation and its
encapsulation both discarded, the hybrid's keygen-plus-encapsulation measure is
exactly `kem₂`'s: `kem₁` contributes an independent keygen and a dead encaps.

Together with `parallel_keygen_snd` this is what makes an adversary that ignores
leg-1's ciphertext a genuine `kem₂` adversary — the AND direction's substance. -/
theorem parallel_encaps_snd
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    {β : Type} [MeasurableSpace β]
    (g : PK₂ → SK₂ → C₂ → ProbComp β) :
    𝒟[(parallel kem₁ kem₂ pub₁ pub₂ combine).keygen >>= fun p =>
        kem₁.encaps p.1.1 >>= fun _ =>
        kem₂.encaps p.1.2 >>= fun ck =>
        g p.1.2 p.2.2 ck.1]
      = 𝒟[kem₂.keygen >>= fun q =>
          kem₂.encaps q.1 >>= fun ck => g q.1 q.2 ck.1] := by
  simp only [parallel, bind_assoc, pure_bind]
  rw [evalDist_bind_bind_swap kem₁.keygen kem₂.keygen
    (fun x q => kem₁.encaps x.1 >>= fun _ => kem₂.encaps q.1 >>= fun ck =>
      g q.1 q.2 ck.1)]
  refine evalDist_bind_congr' kem₂.keygen ?_
  intro q
  exact discard_dependent kem₁.keygen (fun x => kem₁.encaps x.1)
    (kem₂.encaps q.1 >>= fun ck => g q.1 q.2 ck.1)

/-- **The two-keygen marginal: the AND direction's core step.**

`anonSetup` draws a keypair for each of the two recipients, so a branch of the
anonymity game carries *two* hybrid keygens. Both leg-2 halves are live (the
adversary sees both public keys); both leg-1 halves, and leg 1's encapsulation,
are dead.

This says the whole thing marginalizes onto leg 2: two `kem₂` keygens, the
encapsulation, and the continuation. `sel` is the leg-2 public key the branch
encapsulates to (`if b then pk₁ else pk₀`, already projected).

The proof peels the two live leg-2 keygens with `evalDist_bind_congr'` (this is
where explicit `f`/`g` arguments are needed — a bare `?_` leaves the branch
type a metavariable), swaps leg 1's keygen past the second leg-2 keygen with
`evalDist_bind_bind_swap`, and kills the coupled `keygen₁`-`encaps₁` pair with
`discard_dependent`. -/
theorem parallel_twoKeygen_snd
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    {β : Type} [MeasurableSpace β]
    (sel : PK₂ → PK₂ → PK₂)
    (g : PK₂ → PK₂ → C₂ → ProbComp β) :
    𝒟[kem₂.keygen >>= fun q₀ =>
        kem₁.keygen >>= fun x =>
        kem₂.keygen >>= fun q =>
        kem₁.encaps x.1 >>= fun _ =>
        kem₂.encaps (sel q₀.1 q.1) >>= fun ck =>
        g q₀.1 q.1 ck.1]
      = 𝒟[kem₂.keygen >>= fun q₀ =>
          kem₂.keygen >>= fun q =>
          kem₂.encaps (sel q₀.1 q.1) >>= fun ck =>
          g q₀.1 q.1 ck.1] := by
  refine evalDist_bind_congr'
    (f := fun q₀ => kem₁.keygen >>= fun x => kem₂.keygen >>= fun q =>
        kem₁.encaps x.1 >>= fun _ => kem₂.encaps (sel q₀.1 q.1) >>= fun ck =>
        g q₀.1 q.1 ck.1)
    (g := fun q₀ => kem₂.keygen >>= fun q =>
        kem₂.encaps (sel q₀.1 q.1) >>= fun ck => g q₀.1 q.1 ck.1)
    kem₂.keygen ?_
  intro q₀
  rw [evalDist_bind_bind_swap kem₁.keygen kem₂.keygen
    (fun x q => kem₁.encaps x.1 >>= fun _ =>
      kem₂.encaps (sel q₀.1 q.1) >>= fun ck => g q₀.1 q.1 ck.1)]
  refine evalDist_bind_congr'
    (f := fun q => kem₁.keygen >>= fun x => kem₁.encaps x.1 >>= fun _ =>
        kem₂.encaps (sel q₀.1 q.1) >>= fun ck => g q₀.1 q.1 ck.1)
    (g := fun q => kem₂.encaps (sel q₀.1 q.1) >>= fun ck => g q₀.1 q.1 ck.1)
    kem₂.keygen ?_
  intro q
  exact discard_dependent kem₁.keygen (fun x => kem₁.encaps x.1)
    (kem₂.encaps (sel q₀.1 q.1) >>= fun ck => g q₀.1 q.1 ck.1)

/-- **The keypair-indexed two-keygen marginal.** Same shape as
`parallel_twoKeygen_snd`, but the continuation receives each leg-2 keypair whole
rather than only its public half. This is the form a branch of the anonymity
game has: `anonBranch` passes the adversary both meta-addresses as pairs.

The proof is identical; only the argument plumbing differs. -/
theorem parallel_twoKeygen_snd'
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    {β : Type} [MeasurableSpace β]
    (sel : (PK₂ × SK₂) → (PK₂ × SK₂) → PK₂)
    (g : (PK₂ × SK₂) → (PK₂ × SK₂) → C₂ → ProbComp β) :
    𝒟[kem₂.keygen >>= fun q₀ =>
        kem₁.keygen >>= fun x =>
        kem₂.keygen >>= fun q =>
        kem₁.encaps x.1 >>= fun _ =>
        kem₂.encaps (sel q₀ q) >>= fun ck =>
        g q₀ q ck.1]
      = 𝒟[kem₂.keygen >>= fun q₀ =>
          kem₂.keygen >>= fun q =>
          kem₂.encaps (sel q₀ q) >>= fun ck =>
          g q₀ q ck.1] := by
  refine evalDist_bind_congr'
    (f := fun q₀ => kem₁.keygen >>= fun x => kem₂.keygen >>= fun q =>
        kem₁.encaps x.1 >>= fun _ => kem₂.encaps (sel q₀ q) >>= fun ck =>
        g q₀ q ck.1)
    (g := fun q₀ => kem₂.keygen >>= fun q =>
        kem₂.encaps (sel q₀ q) >>= fun ck => g q₀ q ck.1)
    kem₂.keygen ?_
  intro q₀
  rw [evalDist_bind_bind_swap kem₁.keygen kem₂.keygen
    (fun x q => kem₁.encaps x.1 >>= fun _ =>
      kem₂.encaps (sel q₀ q) >>= fun ck => g q₀ q ck.1)]
  refine evalDist_bind_congr'
    (f := fun q => kem₁.keygen >>= fun x => kem₁.encaps x.1 >>= fun _ =>
        kem₂.encaps (sel q₀ q) >>= fun ck => g q₀ q ck.1)
    (g := fun q => kem₂.encaps (sel q₀ q) >>= fun ck => g q₀ q ck.1)
    kem₂.keygen ?_
  intro q
  exact discard_dependent kem₁.keygen (fun x => kem₁.encaps x.1)
    (kem₂.encaps (sel q₀ q) >>= fun ck => g q₀ q ck.1)

end KEM

end PqStealth
