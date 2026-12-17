import PqStealth.KEMAnonymity

/-!
# Parallel hybrid KEMs

A hybrid KEM runs two component KEMs independently and combines their shared
secrets with both public keys and both ciphertexts. Supplying the public-key
reconstruction functions lets decapsulation feed the same bindings to the
combiner without carrying public keys in the ciphertext.

## Scope of the anonymity results

Every anonymity statement here is about `anonAdvantage`, the ciphertext
anonymity game with no decapsulation oracle (ANO-CPA); nothing in this file is
CCA-level. The bounds are per adversary: the hybrid's advantage is bounded by
the advantages of the explicit reductions `redAdv₁`/`redAdv₂`, which are
*different* adversaries (each samples the other leg's two keypairs and
encapsulates under it), so a leg's term carries that reduction's extra cost.
"The hybrid is as anonymous as its PQ leg" therefore holds only as an equality
of suprema over adversaries (`anonAdvantage_parallel_eq₂` gives `≥` through the
projection `projAdv₂`; `anonAdvantage_parallel_le_of_freeRider₁` gives `≤` when
leg 1 is a ciphertext free rider), not as an identity for an arbitrary hybrid
adversary. Since `ProbComp` carries no cost model, those suprema range over
unbounded adversaries; concrete conclusions need the per-adversary forms.
-/

open OracleComp OracleSpec

namespace PqStealth

namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}

/-- A component KEM's secret key reconstructs the public key it was generated
with (e.g. an ECDH viewing secret to its public point, or an ML-KEM `(d, z)`
seed to its encapsulation key). -/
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

/-- Parallel composition of two KEMs: the ciphertext is the pair of component
ciphertexts, and `combine` sees both public keys, both ciphertexts and both
component secrets. The combiner is otherwise arbitrary (it may ignore, reorder
or hash any of its inputs), so concrete hybrids are instances by choice of
`combine`; nothing here fixes a wire format, input order or hash. -/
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

The ciphertext (ANO-CPA) anonymity of `KEM.parallel` is an **AND** of its legs':
both ciphertexts are published, so a distinguisher against either leg lifts to
the hybrid by ignoring the other. These lemmas are the measure-level machinery
that direction needs — the hybrid's marginal measure on one leg is exactly that
leg's own.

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
anonymity game carries two hybrid keygens. Both leg-2 halves are live (the
adversary is handed both public keys); both leg-1 halves, and leg 1's
encapsulation, are dead.

The continuation receives each leg-2 keypair whole, which is the form
`anonBranch` has: it passes the adversary both meta-addresses as pairs.

The proof peels the two live leg-2 keygens with `evalDist_bind_congr'` (explicit
`f`/`g` are required -- a bare `?_` leaves the branch type a metavariable),
swaps leg 1's keygen past the second leg-2 keygen, and kills the coupled
`keygen₁`-`encaps₁` pair with `discard_dependent`. -/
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

set_option maxHeartbeats 2400000 in
/-- **The branch measure equality: the AND direction's last ingredient.**

A branch of the anonymity game carries the two recipient keypairs from
`anonSetup`, so its shape has an outer leg-1 keygen whose encapsulation is
discarded, a mid-chain leg-1 keygen+ditto, and the live leg-2 chain. All the
leg-1 material is dead; the leg-2 chain survives alone.

`sel` is the leg-2 public key the branch encapsulates to, and `g` the
continuation (which receives the ciphertext).

Proof: the per-`x` tail (`htail`) is closed by two `evalDist_bind_congr'` peels
plus `evalDist_bind_const` on the discarded encapsulation; the outer keygen then
drops by `evalDist_bind_const` since `htail` makes its value irrelevant. -/
theorem branch_shape
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    {β : Type} [MeasurableSpace β]
    (sel : PK₂ → PK₂ → PK₂)
    (g : PK₂ → PK₂ → C₂ → ProbComp β) :
    𝒟[kem₁.keygen >>= fun x =>
        kem₂.keygen >>= fun x_1 =>
        kem₁.keygen >>= fun _ =>
        kem₂.keygen >>= fun x_3 =>
        kem₁.encaps x.1 >>= fun _ =>
        kem₂.encaps (sel x_1.1 x_3.1) >>= fun ck =>
        g x_1.1 x_3.1 ck.1]
      = 𝒟[kem₂.keygen >>= fun x_1 =>
          kem₂.keygen >>= fun x_3 =>
          kem₂.encaps (sel x_1.1 x_3.1) >>= fun ck =>
          g x_1.1 x_3.1 ck.1] := by
  have htail : ∀ (x : PK₁ × SK₁),
      𝒟[(kem₂.keygen >>= fun x_1 => kem₁.keygen >>= fun _ =>
            kem₂.keygen >>= fun x_3 => kem₁.encaps x.1 >>= fun _ =>
            kem₂.encaps (sel x_1.1 x_3.1) >>= fun ck => g x_1.1 x_3.1 ck.1)]
        = 𝒟[(kem₂.keygen >>= fun x_1 => kem₂.keygen >>= fun x_3 =>
            kem₂.encaps (sel x_1.1 x_3.1) >>= fun ck => g x_1.1 x_3.1 ck.1)] := by
    intro x
    refine evalDist_bind_congr' (mx := kem₂.keygen)
      (f := fun (x_1 : PK₂ × SK₂) => kem₁.keygen >>= fun _ =>
        kem₂.keygen >>= fun x_3 => kem₁.encaps x.1 >>= fun _ =>
        kem₂.encaps (sel x_1.1 x_3.1) >>= fun ck => g x_1.1 x_3.1 ck.1)
      (g := fun (x_1 : PK₂ × SK₂) => kem₂.keygen >>= fun x_3 =>
        kem₂.encaps (sel x_1.1 x_3.1) >>= fun ck => g x_1.1 x_3.1 ck.1) ?_
    intro x_1
    rw [OracleComp.evalDist_bind_const]
    refine evalDist_bind_congr' (mx := kem₂.keygen)
      (f := fun (x_3 : PK₂ × SK₂) => kem₁.encaps x.1 >>= fun _ =>
        kem₂.encaps (sel x_1.1 x_3.1) >>= fun ck => g x_1.1 x_3.1 ck.1)
      (g := fun (x_3 : PK₂ × SK₂) =>
        kem₂.encaps (sel x_1.1 x_3.1) >>= fun ck => g x_1.1 x_3.1 ck.1) ?_
    intro x_3
    exact OracleComp.evalDist_bind_const (kem₁.encaps x.1)
      (kem₂.encaps (sel x_1.1 x_3.1) >>= fun ck => g x_1.1 x_3.1 ck.1)
  exact (evalDist_bind_congr' (mx := kem₁.keygen)
    (f := fun (x : PK₁ × SK₁) => kem₂.keygen >>= fun x_1 =>
      kem₁.keygen >>= fun _ => kem₂.keygen >>= fun x_3 =>
      kem₁.encaps x.1 >>= fun _ => kem₂.encaps (sel x_1.1 x_3.1) >>= fun ck =>
      g x_1.1 x_3.1 ck.1)
    (g := fun (_ : PK₁ × SK₁) => kem₂.keygen >>= fun x_1 =>
      kem₂.keygen >>= fun x_3 =>
      kem₂.encaps (sel x_1.1 x_3.1) >>= fun ck => g x_1.1 x_3.1 ck.1)
    htail).trans (OracleComp.evalDist_bind_const kem₁.keygen _)

set_option maxHeartbeats 2400000 in
theorem branch_true_inner
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv₂ : StealthScheme.UnlinkAdv PK₂ C₂) :
    𝒟[(parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>=
        (parallel kem₁ kem₂ pub₁ pub₂ combine).anonBranch
          (fun pk0 pk1 c => adv₂ pk0.2 pk1.2 c.2) true]
      = 𝒟[kem₂.anonSetup >>= kem₂.anonBranch adv₂ true] := by
  simp only [ite_true, KEM.anonSetup, KEM.anonBranch, parallel,
    bind_assoc, pure_bind]
  -- goal: kg₁; kg₂; kg₁'; kg₂'; enc₁'; enc₂; adv₂  =  kg₂; kg₂; enc₂; adv₂
  -- (drops are: kg₁ and kg₁' and enc₁')
  refine (evalDist_bind_congr'
    (f := fun (_ : PK₁ × SK₁) => kem₂.keygen >>= fun x =>
      kem₁.keygen >>= fun x_1 => kem₂.keygen >>= fun x_2 =>
      kem₁.encaps x_1.1 >>= fun _ => kem₂.encaps x_2.1 >>= fun ck =>
      adv₂ x.1 x_2.1 ck.1)
    (g := fun (_ : PK₁ × SK₁) => kem₂.keygen >>= fun x =>
      kem₂.keygen >>= fun x_2 =>
      kem₂.encaps x_2.1 >>= fun ck => adv₂ x.1 x_2.1 ck.1)
    (mx := kem₁.keygen) ?_).trans (OracleComp.evalDist_bind_const kem₁.keygen _)
  intro _
  -- kg₂(x); kg₁'(dead); kg₂(x_2); enc₁'(x_1); enc₂(x_2); adv₂
  --          =   kg₂(x); kg₂(x_2); enc₂(x_2); adv₂
  refine evalDist_bind_congr' (mx := kem₂.keygen)
    (f := fun (x : PK₂ × SK₂) => kem₁.keygen >>= fun x_1 =>
      kem₂.keygen >>= fun x_2 => kem₁.encaps x_1.1 >>= fun _ =>
      kem₂.encaps x_2.1 >>= fun ck => adv₂ x.1 x_2.1 ck.1)
    (g := fun (x : PK₂ × SK₂) => kem₂.keygen >>= fun x_2 =>
      kem₂.encaps x_2.1 >>= fun ck => adv₂ x.1 x_2.1 ck.1) ?_
  intro x
  -- goal LHS after intro: kg₁'(x_1); kg₂(x_2); enc₁'(x_1); enc₂(x_2); adv₂
  refine (evalDist_bind_congr' (mx := kem₁.keygen)
    (f := fun (x_1 : PK₁ × SK₁) => kem₂.keygen >>= fun x_2 =>
      kem₁.encaps x_1.1 >>= fun _ => kem₂.encaps x_2.1 >>= fun ck =>
      adv₂ x.1 x_2.1 ck.1)
    (g := fun (_ : PK₁ × SK₁) => kem₂.keygen >>= fun x_2 =>
      kem₂.encaps x_2.1 >>= fun ck => adv₂ x.1 x_2.1 ck.1) ?_).trans
    (OracleComp.evalDist_bind_const kem₁.keygen _)
  intro x_1
  refine evalDist_bind_congr' (mx := kem₂.keygen)
    (f := fun (x_2 : PK₂ × SK₂) => kem₁.encaps x_1.1 >>= fun _ =>
      kem₂.encaps x_2.1 >>= fun ck => adv₂ x.1 x_2.1 ck.1)
    (g := fun (x_2 : PK₂ × SK₂) =>
      kem₂.encaps x_2.1 >>= fun ck => adv₂ x.1 x_2.1 ck.1) ?_
  intro x_2
  exact OracleComp.evalDist_bind_const (kem₁.encaps x_1.1)
    (kem₂.encaps x_2.1 >>= fun ck => adv₂ x.1 x_2.1 ck.1)

/-- Project a hybrid unlinkability adversary onto leg 2: ignore the first
ciphertext and read only the second component of each item. -/
def projAdv₂ (adv₂ : StealthScheme.UnlinkAdv PK₂ C₂) :
    StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂) :=
  fun pk0 pk1 c => adv₂ pk0.2 pk1.2 c.2

set_option maxHeartbeats 2400000 in
theorem branch₂_marginal
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv₂ : StealthScheme.UnlinkAdv PK₂ C₂) (b : Bool) :
    𝒟[(parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>=
        (parallel kem₁ kem₂ pub₁ pub₂ combine).anonBranch (projAdv₂ adv₂) b]
      = 𝒟[kem₂.anonSetup >>= kem₂.anonBranch adv₂ b] := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, KEM.anonSetup, KEM.anonBranch,
      parallel, projAdv₂, bind_assoc, pure_bind]
    exact branch_shape kem₁ kem₂ (fun q₀ _ => q₀) (fun q₀ q ck => adv₂ q₀ q ck)
  · exact branch_true_inner kem₁ kem₂ pub₁ pub₂ combine adv₂

set_option maxHeartbeats 2400000 in
/-- **The AND direction is an EQUALITY, not just a bound.** A hybrid adversary
that ignores leg 1's ciphertext has exactly the advantage of the corresponding
leg-2 adversary — the two branches of each game are the same distribution.

Any break of leg-2 ciphertext anonymity (ANO-CPA) *is* a hybrid break with the
same advantage, so the supremum of the hybrid's advantage over adversaries is at
least leg 2's: a parallel hybrid cannot buy ciphertext anonymity above leg 2's.
This is the lower-bound direction only; the upper bound goes through `redAdv₂`
(`anonAdvantage_parallel_le_of_freeRider₁`). (The `≤` form follows by
`le_of_eq`; the equality is the sharper statement, since the two branches are
literally the same distribution.) -/
theorem anonAdvantage_parallel_eq₂
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv₂ : StealthScheme.UnlinkAdv PK₂ C₂) :
    anonAdvantage (parallel kem₁ kem₂ pub₁ pub₂ combine) (projAdv₂ adv₂)
      = anonAdvantage kem₂ adv₂ := by
  rw [anonAdvantage_eq_branchDistAdvantage, anonAdvantage_eq_branchDistAdvantage]
  simp only [PFunctor.FreeM.boolDistAdvantage]
  rw [branch₂_marginal kem₁ kem₂ pub₁ pub₂ combine adv₂ true,
      branch₂_marginal kem₁ kem₂ pub₁ pub₂ combine adv₂ false]

/-! ## Reduction adversaries for the parallel-hybrid sum bound

The upper bound `anon(par) ≤ anon(leg₁) + anon(leg₂)` is a three-hybrid argument
over H₀ = (enc₁ pk¹₀, enc₂ pk²₀), H₁ = (enc₁ pk¹¹, enc₂ pk²⁰) and
H₂ = (enc₁ pk¹¹, enc₂ pk²¹). `redAdv₁`'s two branches are H₀ and H₁;
`redAdv₂`'s are H₁ and H₂.

Both reductions must generate the *other* leg's **two** keypairs: the hybrid's
`unlinkSetup` draws one keypair per recipient per leg, so a reduction drawing a
single key for the other leg would not be a legal hybrid adversary. (An earlier
draft did exactly that and was wrong.)

What remains: the two branch relations
`𝒟[redAdvᵢ branch b] = 𝒟[hybrid Hᵢ measure]`. Both sides are the same multiset
of independent draws in a different order, so the gap is commutation, not new
mathematics. -/

/-- **Reduction B₁** for the sum bound: leg-1 unlinkability adversary built from a
hybrid one. Leg 2 is held fixed at recipient 0, so its two keypairs are sampled
here; the received leg-1 ciphertext varies between branches H₀ and H₁. -/
def redAdv₁
    {PK₁ C₁ PK₂ SK₂ C₂ K₂ : Type}
    (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    StealthScheme.UnlinkAdv PK₁ C₁ :=
  fun pk1₀ pk1₁ c₁ => do
    let a ← kem₂.keygen
    let b ← kem₂.keygen
    let ck ← kem₂.encaps a.1
    adv (pk1₀, a.1) (pk1₁, b.1) (c₁, ck.1)

set_option maxHeartbeats 2400000 in
theorem b1_branch_false
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    𝒟[kem₁.anonSetup >>= kem₁.anonBranch (redAdv₁ kem₂ adv) false]
      = 𝒟[((parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>= fun a =>
            (parallel kem₁ kem₂ pub₁ pub₂ combine).encaps a.1 >>= fun ck =>
            adv a.1 a.2 ck.1)] := by
  simp only [Bool.false_eq_true, ite_false, KEM.anonSetup, KEM.anonBranch,
    redAdv₁, parallel, bind_assoc, pure_bind]
  -- goal: kg₁; kg₁'; enc₁; kg₂; kg₂'; enc₂; adv  =  kg₁; kg₂; kg₁'; kg₂'; enc₁; enc₂; adv
  -- same six independent draws in a different interleaving. Peel the shared
  -- outer kg₁, then swap the RHS's adjacent kg₂/kg₁' so both sides start with
  -- kg₁'; peel that, then swap the remaining adjacent pairs into alignment.
  refine evalDist_bind_congr' (mx := kem₁.keygen)
    (f := fun (x : PK₁ × SK₁) =>
      kem₁.keygen >>= fun x_1 =>
      kem₁.encaps x.1 >>= fun __x =>
      kem₂.keygen >>= fun a =>
      kem₂.keygen >>= fun b =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1))
    (g := fun (x : PK₁ × SK₁) =>
      kem₂.keygen >>= fun a =>
      kem₁.keygen >>= fun x_1 =>
      kem₂.keygen >>= fun b =>
      kem₁.encaps x.1 >>= fun __x =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1)) ?_
  intro x
  -- kg₁'; enc₁; kg₂; kg₂'; enc₂; adv  =  kg₂; kg₁'; kg₂'; enc₁; enc₂; adv
  -- bring kg₂ to the front of the RHS so both sides start with kg₁'.
  rw [evalDist_bind_bind_swap kem₂.keygen kem₁.keygen
    (fun a x_1 => kem₂.keygen >>= fun b =>
      kem₁.encaps x.1 >>= fun __x =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1))]
  refine evalDist_bind_congr' (mx := kem₁.keygen)
    (f := fun (x_1 : PK₁ × SK₁) =>
      kem₁.encaps x.1 >>= fun __x =>
      kem₂.keygen >>= fun a =>
      kem₂.keygen >>= fun b =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1))
    (g := fun (x_1 : PK₁ × SK₁) =>
      kem₂.keygen >>= fun a =>
      kem₂.keygen >>= fun b =>
      kem₁.encaps x.1 >>= fun __x =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1)) ?_
  intro x_1
  -- enc₁; kg₂; kg₂'; enc₂; adv  =  kg₂; kg₂'; enc₁; enc₂; adv
  rw [evalDist_bind_bind_swap (kem₁.encaps x.1) kem₂.keygen
    (fun __x a => kem₂.keygen >>= fun b =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1))]
  refine evalDist_bind_congr' (mx := kem₂.keygen)
    (f := fun (a : PK₂ × SK₂) =>
      kem₁.encaps x.1 >>= fun __x =>
      kem₂.keygen >>= fun b =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1))
    (g := fun (a : PK₂ × SK₂) =>
      kem₂.keygen >>= fun b =>
      kem₁.encaps x.1 >>= fun __x =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1)) ?_
  intro a
  -- enc₁; kg₂'; enc₂; adv  =  kg₂'; enc₁; enc₂; adv
  rw [evalDist_bind_bind_swap (kem₁.encaps x.1) kem₂.keygen
    (fun __x b => kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1))]

set_option maxHeartbeats 2400000 in
/-- **Reduction B₁'s true branch** matches the hybrid H₁ measure: leg 1
encapsulates to recipient 1 (the *second* leg-1 keygen), while `redAdv₁` keeps
leg 2 pinned to its first keypair (recipient 0). The draw order is the `false`
branch's — `kg₁; kg₁'; enc₁; kg₂; kg₂'; enc₂` against
`kg₁; kg₂; kg₁'; kg₂'; enc₁; enc₂` — so the peel-and-slide proof transfers with
`enc₁` retargeted from `x.1` to `x_1.1`.

The right-hand side is the H₁ hybrid, i.e. `hybridBranch … true false`, written
as an explicit computation to avoid a forward reference to `hybridBranch`. Note
it is **not** `parallel.encaps a.2`, which encapsulates *both* legs to recipient
1 (that is H₂, `redAdv₂`'s domain), whereas `redAdv₁`'s true branch varies only
leg 1. -/
theorem b1_branch_true
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    𝒟[kem₁.anonSetup >>= kem₁.anonBranch (redAdv₁ kem₂ adv) true]
      = 𝒟[((parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>= fun a => do
            let ck₁ ← kem₁.encaps a.2.1
            let ck₂ ← kem₂.encaps a.1.2
            adv a.1 a.2 (ck₁.1, ck₂.1))] := by
  simp only [ite_true, KEM.anonSetup, KEM.anonBranch,
    redAdv₁, parallel, bind_assoc, pure_bind]
  -- goal: kg₁; kg₁'; enc₁(x_1); kg₂; kg₂'; enc₂  =  kg₁; kg₂; kg₁'; kg₂'; enc₁; enc₂
  refine evalDist_bind_congr' (mx := kem₁.keygen)
    (f := fun (x : PK₁ × SK₁) =>
      kem₁.keygen >>= fun x_1 =>
      kem₁.encaps x_1.1 >>= fun __x =>
      kem₂.keygen >>= fun a =>
      kem₂.keygen >>= fun b =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1))
    (g := fun (x : PK₁ × SK₁) =>
      kem₂.keygen >>= fun a =>
      kem₁.keygen >>= fun x_1 =>
      kem₂.keygen >>= fun b =>
      kem₁.encaps x_1.1 >>= fun __x =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1)) ?_
  intro x
  -- bring kg₂ to the front of the RHS so both sides start with kg₁'.
  rw [evalDist_bind_bind_swap kem₂.keygen kem₁.keygen
    (fun a x_1 => kem₂.keygen >>= fun b =>
      kem₁.encaps x_1.1 >>= fun __x =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1))]
  refine evalDist_bind_congr' (mx := kem₁.keygen)
    (f := fun (x_1 : PK₁ × SK₁) =>
      kem₁.encaps x_1.1 >>= fun __x =>
      kem₂.keygen >>= fun a =>
      kem₂.keygen >>= fun b =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1))
    (g := fun (x_1 : PK₁ × SK₁) =>
      kem₂.keygen >>= fun a =>
      kem₂.keygen >>= fun b =>
      kem₁.encaps x_1.1 >>= fun __x =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1)) ?_
  intro x_1
  -- enc₁; kg₂; kg₂'; enc₂; adv  =  kg₂; kg₂'; enc₁; enc₂; adv
  rw [evalDist_bind_bind_swap (kem₁.encaps x_1.1) kem₂.keygen
    (fun __x a => kem₂.keygen >>= fun b =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1))]
  refine evalDist_bind_congr' (mx := kem₂.keygen)
    (f := fun (a : PK₂ × SK₂) =>
      kem₁.encaps x_1.1 >>= fun __x =>
      kem₂.keygen >>= fun b =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1))
    (g := fun (a : PK₂ × SK₂) =>
      kem₂.keygen >>= fun b =>
      kem₁.encaps x_1.1 >>= fun __x =>
      kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1)) ?_
  intro a
  -- enc₁; kg₂'; enc₂; adv  =  kg₂'; enc₁; enc₂; adv
  rw [evalDist_bind_bind_swap (kem₁.encaps x_1.1) kem₂.keygen
    (fun __x b => kem₂.encaps a.1 >>= fun ck =>
      adv (x.1, a.1) (x_1.1, b.1) (__x.1, ck.1))]

/-- **Reduction B₂** for the sum bound: symmetric, with leg 1 held fixed at
recipient 1 (its two keypairs sampled here) and the leg-2 ciphertext varying
between branches H₁ and H₂. -/
def redAdv₂
    {PK₁ SK₁ C₁ K₁ PK₂ C₂ : Type}
    (kem₁ : KEM PK₁ SK₁ C₁ K₁)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    StealthScheme.UnlinkAdv PK₂ C₂ :=
  fun pk2₀ pk2₁ c₂ => do
    let a ← kem₁.keygen
    let b ← kem₁.keygen
    let ck ← kem₁.encaps b.1
    adv (a.1, pk2₀) (b.1, pk2₁) (ck.1, c₂)

/-- An independent key draw `kz` commutes past a dependent
(keygen, encapsulate) block: `mx` draws the key whose encapsulation `my a`
follows, and `kz` is independent of both. Used to slide a foreign leg's keygen
past the (keygen, encaps) pair of the other leg. -/
theorem keygen_commute_encaps_block {α γ δ β : Type} [MeasurableSpace β]
    (mx : ProbComp α) (my : α → ProbComp γ) (kz : ProbComp δ)
    (f : δ → α → γ → ProbComp β) :
    𝒟[do let a ← mx; let b ← my a; let c ← kz; f c a b]
      = 𝒟[do let c ← kz; let a ← mx; let b ← my a; f c a b] := by
  have h₁ : 𝒟[do let a ← mx; let b ← my a; let c ← kz; f c a b]
      = 𝒟[do let a ← mx; let c ← kz; let b ← my a; f c a b] := by
    refine evalDist_bind_congr' (mx := mx) ?_
    intro a
    rw [evalDist_bind_bind_swap (my a) kz (fun b c => f c a b)]
  rw [h₁]
  rw [evalDist_bind_bind_swap mx kz (fun a c => my a >>= fun b => f c a b)]

set_option maxHeartbeats 2400000 in
/-- **Reduction B₂'s true branch** matches the hybrid H₂ measure.

`redAdv₂` encapsulates leg 1 to `b.1` — its *second* keygen, i.e. recipient 1 —
so it is the `true` branch of `kem₂.anonBranch` that agrees with the hybrid's
`encaps a.2` (uniform recipient 1). The `false` branch would encapsulate to
recipient 0 (`a.1`) and is the H₁ relation, which is not the shape `redAdv₂`
produces; hence the `true` variant is the clean one.

Both sides draw the same six independent values — two leg-1 keygens, its
encapsulation to the second, two leg-2 keygens, its encapsulation to the second
— in a different interleaving. The proof swaps the RHS's leading leg-1/leg-2
keygens into the shared `kg₂(X₀)` prefix, then peels the two keygens off each
leg in turn, sliding each foreign keygen past the other leg's
(keygen, encapsulate) block with `keygen_commute_encaps_block`, and finally
swaps the two encapsulations. -/
theorem b2_branch_true
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    𝒟[kem₂.anonSetup >>= kem₂.anonBranch (redAdv₂ kem₁ adv) true]
      = 𝒟[((parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>= fun a =>
            (parallel kem₁ kem₂ pub₁ pub₂ combine).encaps a.2 >>= fun ck =>
            adv a.1 a.2 ck.1)] := by
  simp only [ite_true, KEM.anonSetup, KEM.anonBranch, redAdv₂, parallel,
    bind_assoc, pure_bind]
  -- LHS: kg₂(X₀); kg₂(X₁); enc₂(X₁); kg₁(a₀); kg₁(b₀); enc₁(b₀); adv
  -- RHS: kg₁(a₀); kg₂(X₀); kg₁(b₀); kg₂(X₁); enc₁(b₀); enc₂(X₁); adv
  -- swap the RHS's leading kg₁(a₀)/kg₂(X₀) into the shared prefix.
  rw [evalDist_bind_bind_swap kem₁.keygen kem₂.keygen
    (fun a₀ X₀ => kem₁.keygen >>= fun b₀ => kem₂.keygen >>= fun X₁ =>
      kem₁.encaps b₀.1 >>= fun ck₁ => kem₂.encaps X₁.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))]
  -- peel the shared kg₂(X₀)
  refine evalDist_bind_congr' (mx := kem₂.keygen)
    (f := fun X₀ => kem₂.keygen >>= fun X₁ => kem₂.encaps X₁.1 >>= fun ck₂ =>
      kem₁.keygen >>= fun a₀ => kem₁.keygen >>= fun b₀ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))
    (g := fun X₀ => kem₁.keygen >>= fun a₀ => kem₁.keygen >>= fun b₀ =>
      kem₂.keygen >>= fun X₁ => kem₁.encaps b₀.1 >>= fun ck₁ => kem₂.encaps X₁.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1)) ?_
  intro X₀
  -- move kg₁(a₀) past the (kg₂(X₁), enc₂(X₁)) block on the LHS
  rw [keygen_commute_encaps_block (mx := kem₂.keygen) (my := fun X₁ => kem₂.encaps X₁.1)
    (kz := kem₁.keygen)
    (f := fun a₀ X₁ ck₂ => kem₁.keygen >>= fun b₀ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))]
  -- peel the shared kg₁(a₀)
  refine evalDist_bind_congr' (mx := kem₁.keygen)
    (f := fun a₀ => kem₂.keygen >>= fun X₁ => kem₂.encaps X₁.1 >>= fun ck₂ =>
      kem₁.keygen >>= fun b₀ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))
    (g := fun a₀ => kem₁.keygen >>= fun b₀ => kem₂.keygen >>= fun X₁ =>
      kem₁.encaps b₀.1 >>= fun ck₁ => kem₂.encaps X₁.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1)) ?_
  intro a₀
  -- move kg₁(b₀) past the (kg₂(X₁), enc₂(X₁)) block on the LHS
  rw [keygen_commute_encaps_block (mx := kem₂.keygen) (my := fun X₁ => kem₂.encaps X₁.1)
    (kz := kem₁.keygen)
    (f := fun b₀ X₁ ck₂ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))]
  -- peel the shared kg₁(b₀)
  refine evalDist_bind_congr' (mx := kem₁.keygen)
    (f := fun b₀ => kem₂.keygen >>= fun X₁ => kem₂.encaps X₁.1 >>= fun ck₂ =>
      kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))
    (g := fun b₀ => kem₂.keygen >>= fun X₁ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      kem₂.encaps X₁.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1)) ?_
  intro b₀
  -- peel the shared kg₂(X₁)
  refine evalDist_bind_congr' (mx := kem₂.keygen)
    (f := fun X₁ => kem₂.encaps X₁.1 >>= fun ck₂ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))
    (g := fun X₁ => kem₁.encaps b₀.1 >>= fun ck₁ => kem₂.encaps X₁.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1)) ?_
  intro X₁
  -- swap enc₁(b₀)/enc₂(X₁)
  rw [evalDist_bind_bind_swap (kem₂.encaps X₁.1) (kem₁.encaps b₀.1)
    (fun ck₂ ck₁ => adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))]

/-! ## The parallel-hybrid sum bound

The three hybrids of the sum argument are, per leg, the recipient each leg
encapsulates to: H₀ = (leg₁→0, leg₂→0), H₁ = (leg₁→1, leg₂→0),
H₂ = (leg₁→1, leg₂→1). The hybrid's anonymity advantage is `dist(H₂, H₀)`;
`redAdv₁`'s two branches are H₀ and H₁, `redAdv₂`'s are H₁ and H₂. The triangle
inequality splits `dist(H₂, H₀)` into `dist(H₂, H₁) + dist(H₁, H₀)`, and the
two hypotheses identify those two distances with the two reductions' advantages.
-/

/-- Mixed parallel-hybrid branch: leg 1 encapsulates to recipient `b₁`, leg 2 to
recipient `b₂`, both under the two-recipient `parallel` setup. H₀, H₁, H₂ are
`hybridBranch … false false`, `hybridBranch … true false`, `hybridBranch … true
true`. The body draws each leg's encapsulation directly (not through
`parallel.encaps`) so it matches the shape `parallel.anonBranch` reduces to after
projecting the ciphertext. -/
def hybridBranch
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) (b₁ b₂ : Bool) : ProbComp Bool :=
  (parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>= fun a => do
    let ck₁ ← kem₁.encaps (if b₁ then a.2.1 else a.1.1)
    let ck₂ ← kem₂.encaps (if b₂ then a.2.2 else a.1.2)
    adv a.1 a.2 (ck₁.1, ck₂.1)

/-- **The parallel-hybrid SUM bound.** A three-hybrid argument over
H₀ = (enc₁ pk¹₀, enc₂ pk²₀), H₁ = (enc₁ pk¹¹, enc₂ pk²⁰) and
H₂ = (enc₁ pk¹¹, enc₂ pk²¹): the hybrid's anonymity advantage is `dist(H₂, H₀)`,
which the triangle inequality splits into `dist(H₂, H₁) + dist(H₁, H₀)`; those
two distances are exactly the advantages of the two reductions (`redAdv₂` and
`redAdv₁`). The two branch-relation equalities are taken as hypotheses, so the
theorem does not depend on their proofs (`b1_branch_false`, `b2_branch_true`). -/
theorem anonAdvantage_parallel_le_sum
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂))
    (h₁ : anonAdvantage kem₁ (redAdv₁ kem₂ adv)
            = (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false).boolDistAdvantage
                (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv false false))
    (h₂ : anonAdvantage kem₂ (redAdv₂ kem₁ adv)
            = (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true true).boolDistAdvantage
                (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false)) :
    anonAdvantage (parallel kem₁ kem₂ pub₁ pub₂ combine) adv
      ≤ anonAdvantage kem₁ (redAdv₁ kem₂ adv) + anonAdvantage kem₂ (redAdv₂ kem₁ adv) := by
  rw [anonAdvantage_eq_branchDistAdvantage]
  have hpar_true : (parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>=
        (parallel kem₁ kem₂ pub₁ pub₂ combine).anonBranch adv true
      = hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true true := by
    simp [hybridBranch, parallel, KEM.anonSetup, KEM.anonBranch, bind_assoc]
  have hpar_false : (parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>=
        (parallel kem₁ kem₂ pub₁ pub₂ combine).anonBranch adv false
      = hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv false false := by
    simp [hybridBranch, parallel, KEM.anonSetup, KEM.anonBranch, bind_assoc]
  rw [hpar_true, hpar_false]
  calc (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true true).boolDistAdvantage
          (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv false false)
      ≤ (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true true).boolDistAdvantage
          (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false)
        + (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false).boolDistAdvantage
          (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv false false) :=
          ProbComp.boolDistAdvantage_triangle _ _ _
    _ = anonAdvantage kem₂ (redAdv₂ kem₁ adv) + anonAdvantage kem₁ (redAdv₁ kem₂ adv) := by
          rw [← h₂, ← h₁]
    _ = anonAdvantage kem₁ (redAdv₁ kem₂ adv) + anonAdvantage kem₂ (redAdv₂ kem₁ adv) := by
          rw [add_comm]

set_option maxHeartbeats 2400000 in
/-- **A free-riding leg contributes nothing to anonymity.** If a KEM's ciphertext
marginal does not depend on the recipient's public key, its anonymity advantage
is exactly zero: the two branches of the anonymity game are the same measure.

For the classical leg of a parallel hybrid this is Bao--Pan Lemma 4's payoff —
the leg's reduction term vanishes, so the hybrid's ANO-CPA advantage is bounded
by that of the reduction `redAdv₂` against the PQ leg
(`anonAdvantage_parallel_le_of_freeRider₁`), up to that reduction's cost; it is
equal to the PQ leg's anonymity only as a supremum over adversaries.
Note the proof pins the measurable structure on the ciphertext to `⊤` and uses
the free-rider hypothesis at that instance, which is why `CiphertextFreeRider`
quantifies its instance *inside*. -/
theorem anonAdvantage_eq_zero_of_freeRider {PK SK C K : Type} (kem : KEM PK SK C K)
    (adv : StealthScheme.UnlinkAdv PK C)
    (h : ∀ [MeasurableSpace C] (pk pk' : PK),
      𝒟[Prod.fst <$> kem.encaps pk] = 𝒟[Prod.fst <$> kem.encaps pk']) :
    anonAdvantage kem adv = 0 := by
  let : MeasurableSpace C := ⊤
  rw [anonAdvantage_eq_branchDistAdvantage]
  have hbr : ∀ (pk0 pk1 : PK),
      𝒟[kem.encaps pk1 >>= fun ck => adv pk0 pk1 ck.1]
        = 𝒟[kem.encaps pk0 >>= fun ck => adv pk0 pk1 ck.1] := by
    intro pk0 pk1
    have e : ∀ (p : PK),
        𝒟[(Prod.fst <$> kem.encaps p) >>= (fun c => adv pk0 pk1 c)]
          = 𝒟[kem.encaps p >>= fun ck => adv pk0 pk1 ck.1] := fun p => by
      rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_def, pure_bind]
    rw [← e pk1, ← e pk0]
    exact evalDist_bind_congr_left_of_forall (h pk1 pk0) (fun c => adv pk0 pk1 c)
  have hmeq : 𝒟[kem.anonSetup >>= kem.anonBranch adv true]
      = 𝒟[kem.anonSetup >>= kem.anonBranch adv false] := by
    refine evalDist_bind_congr' (β := Bool) kem.anonSetup ?_
    intro ⟨pk0, pk1⟩
    simp only [KEM.anonBranch, Bool.false_eq_true, ite_false, ite_true]
    exact hbr pk0 pk1
  unfold PFunctor.FreeM.boolDistAdvantage
  rw [hmeq, MeasureTheory.Measure.boolDist_self]
  simp only [ENNReal.toReal_zero]

/-! ## Collapsing a free-riding first leg

With leg 1 a ciphertext free rider, the three-hybrid sum bound collapses to the
leg-2 term. `h₁` of `anonAdvantage_parallel_le_sum` holds with both sides zero:
the reduction's advantage by `anonAdvantage_eq_zero_of_freeRider`, and
`dist(H₁, H₀)` because H₀ and H₁ differ only in leg 1's recipient
(`hybridBranch_freeRider₁`). `h₂` is the pair of branch relations
`b2_branch_true` / `b2_branch_false`.
-/

set_option maxHeartbeats 2400000 in
/-- **Reduction B₂'s false branch** matches the hybrid H₁ measure
(`hybridBranch … true false`): leg 1 encapsulates to recipient 1 (`redAdv₂`'s
second leg-1 keygen) and leg 2 to recipient 0. Same six independent draws as
`b2_branch_true`, with the leg-2 encapsulation keyed by the first leg-2 keygen;
the proof is that one's peel-and-slide sequence with `enc₂(X₀)` in place of
`enc₂(X₁)`. -/
theorem b2_branch_false
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    𝒟[kem₂.anonSetup >>= kem₂.anonBranch (redAdv₂ kem₁ adv) false]
      = 𝒟[hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false] := by
  simp only [Bool.false_eq_true, ite_false, ite_true, KEM.anonSetup, KEM.anonBranch, redAdv₂,
    hybridBranch, parallel, bind_assoc, pure_bind]
  -- LHS: kg₂(X₀); kg₂(X₁); enc₂(X₀); kg₁(a₀); kg₁(b₀); enc₁(b₀); adv
  -- RHS: kg₁(a₀); kg₂(X₀); kg₁(b₀); kg₂(X₁); enc₁(b₀); enc₂(X₀); adv
  rw [evalDist_bind_bind_swap kem₁.keygen kem₂.keygen
    (fun a₀ X₀ => kem₁.keygen >>= fun b₀ => kem₂.keygen >>= fun X₁ =>
      kem₁.encaps b₀.1 >>= fun ck₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))]
  -- peel the shared kg₂(X₀)
  refine evalDist_bind_congr' (mx := kem₂.keygen)
    (f := fun X₀ => kem₂.keygen >>= fun X₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      kem₁.keygen >>= fun a₀ => kem₁.keygen >>= fun b₀ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))
    (g := fun X₀ => kem₁.keygen >>= fun a₀ => kem₁.keygen >>= fun b₀ =>
      kem₂.keygen >>= fun X₁ => kem₁.encaps b₀.1 >>= fun ck₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1)) ?_
  intro X₀
  -- move kg₁(a₀) past the (kg₂(X₁), enc₂(X₀)) block on the LHS
  rw [keygen_commute_encaps_block (mx := kem₂.keygen) (my := fun _ => kem₂.encaps X₀.1)
    (kz := kem₁.keygen)
    (f := fun a₀ X₁ ck₂ => kem₁.keygen >>= fun b₀ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))]
  -- peel the shared kg₁(a₀)
  refine evalDist_bind_congr' (mx := kem₁.keygen)
    (f := fun a₀ => kem₂.keygen >>= fun X₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      kem₁.keygen >>= fun b₀ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))
    (g := fun a₀ => kem₁.keygen >>= fun b₀ => kem₂.keygen >>= fun X₁ =>
      kem₁.encaps b₀.1 >>= fun ck₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1)) ?_
  intro a₀
  -- move kg₁(b₀) past the (kg₂(X₁), enc₂(X₀)) block on the LHS
  rw [keygen_commute_encaps_block (mx := kem₂.keygen) (my := fun _ => kem₂.encaps X₀.1)
    (kz := kem₁.keygen)
    (f := fun b₀ X₁ ck₂ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))]
  -- peel the shared kg₁(b₀)
  refine evalDist_bind_congr' (mx := kem₁.keygen)
    (f := fun b₀ => kem₂.keygen >>= fun X₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))
    (g := fun b₀ => kem₂.keygen >>= fun X₁ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      kem₂.encaps X₀.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1)) ?_
  intro b₀
  -- peel the shared kg₂(X₁)
  refine evalDist_bind_congr' (mx := kem₂.keygen)
    (f := fun X₁ => kem₂.encaps X₀.1 >>= fun ck₂ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))
    (g := fun X₁ => kem₁.encaps b₀.1 >>= fun ck₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1)) ?_
  intro X₁
  -- swap enc₂(X₀)/enc₁(b₀)
  rw [evalDist_bind_bind_swap (kem₂.encaps X₀.1) (kem₁.encaps b₀.1)
    (fun ck₂ ck₁ => adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))]

/-- The right-hand side of `b2_branch_true` is the hybrid H₂
(`hybridBranch … true true`) as a computation: unfolding `parallel.encaps`
and dropping its `pure` leaves exactly the two direct encapsulations. -/
theorem hybridBranch_true_true_eq
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    ((parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>= fun a =>
        (parallel kem₁ kem₂ pub₁ pub₂ combine).encaps a.2 >>= fun ck =>
        adv a.1 a.2 ck.1)
      = hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true true := by
  simp only [hybridBranch, parallel, ite_true, bind_assoc, pure_bind]

/-- The right-hand side of `b1_branch_true` is the hybrid H₁
(`hybridBranch … true false`): leg 1 to recipient 1, leg 2 to recipient 0. -/
theorem hybridBranch_true_false_eq
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    ((parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>= fun a => do
        let ck₁ ← kem₁.encaps a.2.1
        let ck₂ ← kem₂.encaps a.1.2
        adv a.1 a.2 (ck₁.1, ck₂.1))
      = hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false := by
  simp only [hybridBranch, Bool.false_eq_true, ite_true, ite_false]

/-- The right-hand side of `b1_branch_false` is the hybrid H₀
(`hybridBranch … false false`): both legs to recipient 0. -/
theorem hybridBranch_false_false_eq
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    ((parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>= fun a =>
        (parallel kem₁ kem₂ pub₁ pub₂ combine).encaps a.1 >>= fun ck =>
        adv a.1 a.2 ck.1)
      = hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv false false := by
  simp only [hybridBranch, parallel, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]

/-- **`h₁` of `anonAdvantage_parallel_le_sum` is a theorem.** Combining
`b1_branch_true` (the `true` branch is H₁) and `b1_branch_false` (the `false`
branch is H₀) with `anonAdvantage_eq_branchDistAdvantage` identifies the
reduction's advantage with the H₁/H₀ distributional distance, discharging the
hypothesis with no further assumption on the component KEMs. -/
theorem h₁_of_branch_relations
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    anonAdvantage kem₁ (redAdv₁ kem₂ adv)
      = (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false).boolDistAdvantage
          (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv false false) := by
  rw [anonAdvantage_eq_branchDistAdvantage]
  unfold PFunctor.FreeM.boolDistAdvantage
  rw [b1_branch_true kem₁ kem₂ pub₁ pub₂ combine adv,
    b1_branch_false kem₁ kem₂ pub₁ pub₂ combine adv,
    hybridBranch_true_false_eq kem₁ kem₂ pub₁ pub₂ combine adv,
    hybridBranch_false_false_eq kem₁ kem₂ pub₁ pub₂ combine adv]

/-- **Leg 1's recipient is invisible in the hybrid.** If leg 1's ciphertext
marginal does not depend on the public key, the mixed hybrid's measure does not
depend on which recipient leg 1 encapsulates to. Only `ck₁.1` reaches the
adversary, so the leg-1 draw factors through `Prod.fst <$> kem₁.encaps _`, where
the free-rider hypothesis applies under the bind. -/
theorem hybridBranch_freeRider₁
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂))
    (h : ∀ [MeasurableSpace C₁] (pk pk' : PK₁),
      𝒟[Prod.fst <$> kem₁.encaps pk] = 𝒟[Prod.fst <$> kem₁.encaps pk'])
    (b₁ b₁' b₂ : Bool) :
    𝒟[hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv b₁ b₂]
      = 𝒟[hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv b₁' b₂] := by
  let : MeasurableSpace C₁ := ⊤
  unfold hybridBranch
  refine evalDist_bind_congr' (mx := (parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup)
    (f := fun a => kem₁.encaps (if b₁ then a.2.1 else a.1.1) >>= fun ck₁ =>
      kem₂.encaps (if b₂ then a.2.2 else a.1.2) >>= fun ck₂ => adv a.1 a.2 (ck₁.1, ck₂.1))
    (g := fun a => kem₁.encaps (if b₁' then a.2.1 else a.1.1) >>= fun ck₁ =>
      kem₂.encaps (if b₂ then a.2.2 else a.1.2) >>= fun ck₂ => adv a.1 a.2 (ck₁.1, ck₂.1)) ?_
  intro a
  have e : ∀ p : PK₁,
      𝒟[(Prod.fst <$> kem₁.encaps p) >>= fun c₁ =>
          kem₂.encaps (if b₂ then a.2.2 else a.1.2) >>= fun ck₂ => adv a.1 a.2 (c₁, ck₂.1)]
        = 𝒟[kem₁.encaps p >>= fun ck₁ =>
          kem₂.encaps (if b₂ then a.2.2 else a.1.2) >>= fun ck₂ =>
            adv a.1 a.2 (ck₁.1, ck₂.1)] := fun p => by
    rw [map_eq_bind_pure_comp, bind_assoc]
    simp only [Function.comp_def, pure_bind]
  rw [← e, ← e]
  exact evalDist_bind_congr_left_of_forall (h _ _) _

/-- **A parallel hybrid with a free-riding first leg is bounded by its second
leg's reduction.** The sum bound `anonAdvantage_parallel_le_sum` with its leg-1
term zero: the hybrid's ANO-CPA advantage against `adv` is at most that of
`redAdv₂ kem₁ adv` against `kem₂` alone.

This is the ciphertext-level (CPA, no decapsulation oracle) form of Bao–Pan
Lemma 4's collapse, and an upper bound rather than an equality: `redAdv₂ kem₁ adv`
is a different adversary from `adv`, costlier by two leg-1 keygens and one
leg-1 encapsulation. With `anonAdvantage_parallel_eq₂` it gives equality with
leg 2's anonymity only as a supremum over adversaries. No projection of the
hybrid adversary onto a leg is used: `redAdv₂` *simulates* leg 1 (sampling both
of its keypairs and encapsulating to recipient 1), so the bound holds for
adversaries that correlate their verdict across legs. -/
theorem anonAdvantage_parallel_le_of_freeRider₁
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂))
    (h : ∀ [MeasurableSpace C₁] (pk pk' : PK₁),
      𝒟[Prod.fst <$> kem₁.encaps pk] = 𝒟[Prod.fst <$> kem₁.encaps pk']) :
    anonAdvantage (parallel kem₁ kem₂ pub₁ pub₂ combine) adv
      ≤ anonAdvantage kem₂ (redAdv₂ kem₁ adv) := by
  have h0 : anonAdvantage kem₁ (redAdv₁ kem₂ adv) = 0 :=
    anonAdvantage_eq_zero_of_freeRider kem₁ (redAdv₁ kem₂ adv) h
  have h₁ : anonAdvantage kem₁ (redAdv₁ kem₂ adv)
      = (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false).boolDistAdvantage
          (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv false false) := by
    rw [h0]
    unfold PFunctor.FreeM.boolDistAdvantage
    rw [hybridBranch_freeRider₁ kem₁ kem₂ pub₁ pub₂ combine adv h true false false,
      MeasureTheory.Measure.boolDist_self, ENNReal.toReal_zero]
  have h₂ : anonAdvantage kem₂ (redAdv₂ kem₁ adv)
      = (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true true).boolDistAdvantage
          (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false) := by
    rw [anonAdvantage_eq_branchDistAdvantage]
    unfold PFunctor.FreeM.boolDistAdvantage
    rw [b2_branch_true kem₁ kem₂ pub₁ pub₂ combine adv,
      b2_branch_false kem₁ kem₂ pub₁ pub₂ combine adv,
      hybridBranch_true_true_eq kem₁ kem₂ pub₁ pub₂ combine adv]
  have hsum := anonAdvantage_parallel_le_sum kem₁ kem₂ pub₁ pub₂ combine adv h₁ h₂
  rwa [h0, zero_add] at hsum

set_option maxHeartbeats 2400000 in
/-- **The sum bound with both branch relations discharged.** Both hypotheses of
`anonAdvantage_parallel_le_sum` are now proved, so the hybrid's ANO-CPA
advantage against `adv` is at most the sum of the ANO-CPA advantages of the two
reductions `redAdv₁ kem₂ adv` and `redAdv₂ kem₁ adv` against the legs. -/
theorem anonAdvantage_parallel_le_sum_uncond
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    anonAdvantage (parallel kem₁ kem₂ pub₁ pub₂ combine) adv
      ≤ anonAdvantage kem₁ (redAdv₁ kem₂ adv) + anonAdvantage kem₂ (redAdv₂ kem₁ adv) := by
  refine anonAdvantage_parallel_le_sum kem₁ kem₂ pub₁ pub₂ combine adv ?_ ?_
  · exact h₁_of_branch_relations kem₁ kem₂ pub₁ pub₂ combine adv
  · rw [anonAdvantage_eq_branchDistAdvantage]
    unfold PFunctor.FreeM.boolDistAdvantage
    rw [b2_branch_true kem₁ kem₂ pub₁ pub₂ combine adv,
      b2_branch_false kem₁ kem₂ pub₁ pub₂ combine adv,
      hybridBranch_true_true_eq kem₁ kem₂ pub₁ pub₂ combine adv]

end KEM

/-! ## The classical free-rider condition (Bao–Pan Lemma 4)

A parallel hybrid's ciphertext (ANO-CPA) anonymity is an AND of its legs, but a
leg whose ciphertext does not depend on the recipient contributes *exactly zero*
to the sum bound: it reveals which key it is for only through the other leg.
`CiphertextFreeRider` is that recipient-independence condition on the
ciphertext marginal. It is a predicate over an arbitrary KEM — the ML-KEM
instantiations that consume it live elsewhere; the definition and its
non-vacuity controls belong here, with the `parallel` machinery they
constrain. -/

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

/-! ## `CiphertextFreeRider` is a real constraint: a witness and a negative
control

The hypothesis is easy to mis-state — the first attempt at it compared the whole
`(C, K)` pair, which no usable KEM satisfies, and the second made the measurable
structure a parameter, which made it vacuously true. Both would have been caught
by asking whether the predicate is *inhabited* and whether it *fails* where it
should. These two declarations are that check, kept in-tree so the next
formulation change trips over them.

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
  simp only [MeasurableSet.singleton, MeasureTheory.Measure.dirac_apply', Set.mem_singleton_iff,
    Set.indicator_of_mem, Pi.one_apply, Prod.mk.injEq, Bool.false_eq_true, and_false, not_false_eq_true,
    Set.indicator_of_notMem, one_ne_zero] at this

end PqStealth
