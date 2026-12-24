import PqStealth.Hybrid.HybridKEM.Parallel
import PqStealth.KEM.KEMAnonymity.Basic

/-!
# Leg-2 marginals of a parallel hybrid

The measure-level marginalization of `KEM.parallel` onto leg 2 (`discard_*`, `parallel_keygen_snd`, `branch₂_marginal`) and `anonAdvantage_parallel_eq₂`: a hybrid adversary that ignores leg 1's ciphertext has exactly leg 2's anonymity advantage.

## Main definitions

* `PqStealth.KEM.projAdv₂`: projects a hybrid unlinkability adversary onto leg 2

## Main statements

* `PqStealth.KEM.anonAdvantage_parallel_eq₂`: a hybrid adversary that ignores leg 1's ciphertext
  has exactly the corresponding leg-2 adversary's advantage
-/

open OracleComp OracleSpec

namespace PqStealth

namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}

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


end KEM

end PqStealth
