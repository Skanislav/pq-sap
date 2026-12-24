import PqStealth.Hybrid.HybridKEM.Parallel
import PqStealth.KEM.KEMAnonymity.Basic

/-!
# The parallel-hybrid sum bound

The reduction adversaries, their branch relations against the three hybrids H₀, H₁, H₂
(`b1_branch_false`, `b1_branch_true`, `b2_branch_true`), and the sum bound that they give.

## Main definitions

* `PqStealth.KEM.redAdv₁`: leg-1 unlinkability adversary built from a hybrid one
* `PqStealth.KEM.redAdv₂`: leg-2 unlinkability adversary built from a hybrid one

## Main statements

* `PqStealth.KEM.anonAdvantage_parallel_le_sum`: hybrid anonymity is at most the two reductions' sum
-/

open OracleComp OracleSpec

namespace PqStealth

namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}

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

The right-hand side is the H₁ hybrid, `hybridBranch … true false`, written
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

`redAdv₂` encapsulates leg 1 to `b.1` — its *second* keygen, that is, recipient 1 —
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
    simp only [anonSetup, parallel, bind_pure_comp, map_bind, Functor.map_map, bind_assoc,
      bind_map_left, anonBranch, ↓reduceIte, hybridBranch]
  have hpar_false : (parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>=
        (parallel kem₁ kem₂ pub₁ pub₂ combine).anonBranch adv false
      = hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv false false := by
    simp only [anonSetup, parallel, bind_pure_comp, map_bind, Functor.map_map, bind_assoc,
      bind_map_left, anonBranch, Bool.false_eq_true, ↓reduceIte, hybridBranch]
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


end KEM

end PqStealth
