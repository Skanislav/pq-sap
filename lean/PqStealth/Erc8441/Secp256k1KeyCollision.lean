import PqStealth.Erc8441.CCAHybridMLKEM1024
import PqStealth.Erc8441.Scheme3ROMDetection

/-!
# Public-key collisions of the secp256k1 leg

`KEM.keyCollisionProb kem₁ kem₂` is the probability that two independent key generations of a
two-leg hybrid agree on both public keys. It is one term of the hybrid ANO-CCA bound
(`CCAHybridBound`). This module evaluates it for the secp256k1 leg.

* `KEM.keyCollisionProb_eq_mul`: the four key generations are independent, so the probability is
  the product of the two per-leg public-key collision probabilities.
* `secp256k1KEM_keygen_pk_eq_le`: two independent key generations of `secp256k1KEM` give the same
  public key with probability at most `1 / (n - 1)`. The secret is uniform on the `n - 1` nonzero
  scalars and `r ↦ r • G` is injective (`smul_generator_injective`).
* `secp256k1KEM_keyCollisionProb_le_mul`: the second leg contributes the factor of its own
  public-key collision probability. That factor is `1` for a leg whose public key is constant, so
  `1 / (n - 1)` is the best bound that does not depend on the second leg.

`hp`, `hord` and `hn` are the SEC 2 facts, kept as parameters as in `Secp256k1KEM`. No ML-KEM-1024
value is proved here: the ML-KEM-1024 public-key collision probability is bounded by `1`.

## Main statements

* `PqStealth.Erc8441.secp256k1KEM_keyCollisionProb_le`:
  `keyCollisionProb (secp256k1KEM …) kem₂ ≤ 1 / (n - 1)` for every second leg.
* `PqStealth.Erc8441.erc8441_scheme3_rom_falsePositiveRate_le_sec2`: the random-oracle
  false-positive bound with key-collision term `1 / (n - 1)` and the SEC 2 facts discharged.
* `PqStealth.mlkem1024_hybrid_ANO_CCA_Advantage_le_keyCollision`:
  `mlkem1024_hybrid_ANO_CCA_Advantage_le` with `keyCollisionProb` replaced by `1 / (n - 1)`; the
  ML-KEM-1024 terms, `γ` and `δ₂` stay open.

## References

* [SEC2]: the secp256k1 group order `n` and the facts `hp`, `hord` and `hn`.
-/

open OracleComp OracleSpec MeasureTheory ENNReal
open MLKEM MLKEM.Concrete PqStealth.Erc8441

namespace PqStealth

namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ : Type}

/-- **The key-collision probability factors over the legs.** The four key generations are
independent, so both public keys collide with the product of the two per-leg collision
probabilities. Neither key generation needs to be lossless. -/
theorem keyCollisionProb_eq_mul (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) :
    keyCollisionProb kem₁ kem₂ =
      Pr{let a₀ ← kem₁.keygen; let a₁ ← kem₁.keygen}[a₀.1 = a₁.1] *
        Pr{let b₀ ← kem₂.keygen; let b₁ ← kem₂.keygen}[b₀.1 = b₁.1] := by
  have hswap : keyCollisionProb kem₁ kem₂ =
      Pr{let a₀ ← kem₁.keygen; let a₁ ← kem₁.keygen; let b₀ ← kem₂.keygen; let b₁ ← kem₂.keygen}[
        a₀.1 = a₁.1 ∧ b₀.1 = b₁.1] := by
    have h := prEvent_bind_congr kem₁.keygen
      (fun a₀ => kem₂.keygen >>= fun b₀ => kem₁.keygen >>= fun a₁ =>
        (fun b₁ => a₀.1 = a₁.1 ∧ b₀.1 = b₁.1) <$> kem₂.keygen)
      (fun a₀ => kem₁.keygen >>= fun a₁ => kem₂.keygen >>= fun b₀ =>
        (fun b₁ => a₀.1 = a₁.1 ∧ b₀.1 = b₁.1) <$> kem₂.keygen)
      (fun x : Prop => x) (fun x : Prop => x) fun a₀ => by
        simp only [id_map']
        exact OracleComp.prEvent_bind_bind_swap kem₂.keygen kem₁.keygen
          fun b₀ a₁ => (fun b₁ => a₀.1 = a₁.1 ∧ b₀.1 = b₁.1) <$> kem₂.keygen
    simpa only [keyCollisionProb, id_map'] using h
  have hpair := prEvent_bind_bind_and
    (do let a₀ ← kem₁.keygen; let a₁ ← kem₁.keygen; pure (a₀, a₁))
    (do let b₀ ← kem₂.keygen; let b₁ ← kem₂.keygen; pure (b₀, b₁))
    (fun x => x.1.1 = x.2.1) (fun y => y.1.1 = y.2.1)
  simp only [bind_assoc, map_bind, bind_pure_comp, Functor.map_map, bind_map_left] at hpair
  rw [hswap]
  exact hpair

/-- Both public keys collide at most as often as the first leg's public key alone. -/
theorem keyCollisionProb_le_left (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) :
    keyCollisionProb kem₁ kem₂ ≤
      Pr{let a₀ ← kem₁.keygen; let a₁ ← kem₁.keygen}[a₀.1 = a₁.1] := by
  rw [keyCollisionProb_eq_mul]
  exact mul_le_of_le_one_right' (prEvent_le_one _)

end KEM

namespace Erc8441

/-- Scalar multiplication of the generator is injective on `ZMod n`: the generator is not the
identity and the scalars form a field. -/
theorem smul_generator_injective (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n) :
    letI := pointGroup hp
    letI := scalarModule hp hord
    Function.Injective fun r : ZMod Secp256k1.n => r • generator := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  intro r s h
  by_contra hrs
  refine smul_generator_ne_zero hp hord hn (sub_ne_zero.mpr hrs) ?_
  rw [sub_smul]
  exact sub_eq_zero.mpr h

/-- There are `n - 1` nonzero scalars: they are the units of the field `ZMod n`. -/
theorem natCard_nonzeroScalar (hn : Nat.Prime Secp256k1.n) :
    Nat.card {x : ZMod Secp256k1.n // x ≠ 0} = Secp256k1.n - 1 := by
  have : Fact (Nat.Prime Secp256k1.n) := ⟨hn⟩
  rw [← ZMod.card_units Secp256k1.n, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr unitsEquivNeZero.symm

/-- A key generation of the secp256k1 leg outputs a fixed public key with probability at most
`1 / (n - 1)`. -/
theorem secp256k1KEM_keygen_pk_eq_point_le {K : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K)
    (P : Secp256k1Point) :
    Pr{let a ← (secp256k1KEM hp hord hn f).keygen}[P = a.1] ≤
      1 / ((Secp256k1.n - 1 : Nat) : ℝ≥0∞) := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  have : Fact (Nat.Prime Secp256k1.n) := ⟨hn⟩
  have : Nonempty {x : ZMod Secp256k1.n // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  let _ := SampleableType.subtype (ZMod Secp256k1.n) (· ≠ 0)
  have hkey : Pr{let a ← (secp256k1KEM hp hord hn f).keygen}[P = a.1] =
      Pr{let x ← ($ᵗ {x : ZMod Secp256k1.n // x ≠ 0} :
        ProbComp {x : ZMod Secp256k1.n // x ≠ 0})}[x.1 • generator = P] := by
    simp only [secp256k1KEM, nonzeroScalar, bind_pure_comp, Functor.map_map]
    exact prEvent_congr _ _ _ fun _ => eq_comm
  rw [hkey, one_div, ← natCard_nonzeroScalar hn]
  exact SampleableType.prEvent_uniformSample_apply_eq_le
    (fun _ _ h => Subtype.ext (smul_generator_injective hp hord hn h)) P

/-- **Public-key collisions of the secp256k1 leg.** Two independent key generations of
`secp256k1KEM` give the same public key with probability at most `1 / (n - 1)`: the secret is
uniform on the `n - 1` nonzero scalars and `r ↦ r • G` is injective. -/
theorem secp256k1KEM_keygen_pk_eq_le {K : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K) :
    Pr{let a₀ ← (secp256k1KEM hp hord hn f).keygen; let a₁ ← (secp256k1KEM hp hord hn f).keygen}[
      a₀.1 = a₁.1] ≤
      1 / ((Secp256k1.n - 1 : Nat) : ℝ≥0∞) := by
  have h := prEvent_bind_le_of_forall_le (secp256k1KEM hp hord hn f).keygen
    (fun a₀ => (fun a₁ : Secp256k1Point × ZMod Secp256k1.n => a₀.1 = a₁.1) <$>
      (secp256k1KEM hp hord hn f).keygen) (fun x : Prop => x)
    (ε := 1 / ((Secp256k1.n - 1 : Nat) : ℝ≥0∞))
    fun a₀ => by
      simpa only [Functor.map_map] using secp256k1KEM_keygen_pk_eq_point_le hp hord hn f a₀.1
  simpa only [map_bind, Functor.map_map] using h

/-- **The key-collision term with a secp256k1 first leg.** For every second leg, both public
keys of two independent key generations collide with probability at most `1 / (n - 1)`. The
second leg's own collision probability is bounded by `1` here; `1 / (n - 1)` is attained up to
the secp256k1 bound by a second leg with a constant public key. -/
theorem secp256k1KEM_keyCollisionProb_le {K PK₂ SK₂ C₂ K₂ : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K)
    (kem₂ : KEM PK₂ SK₂ C₂ K₂) :
    KEM.keyCollisionProb (secp256k1KEM hp hord hn f) kem₂ ≤
      1 / ((Secp256k1.n - 1 : Nat) : ℝ≥0∞) :=
  (KEM.keyCollisionProb_le_left _ kem₂).trans (secp256k1KEM_keygen_pk_eq_le hp hord hn f)

/-- The key-collision term with a secp256k1 first leg, keeping the second leg's factor: at most
`1 / (n - 1)` times the probability that two key generations of the second leg give the same
public key. -/
theorem secp256k1KEM_keyCollisionProb_le_mul {K PK₂ SK₂ C₂ K₂ : Type}
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (f : Secp256k1Point → K) (kem₂ : KEM PK₂ SK₂ C₂ K₂) :
    KEM.keyCollisionProb (secp256k1KEM hp hord hn f) kem₂ ≤
      1 / ((Secp256k1.n - 1 : Nat) : ℝ≥0∞) *
        Pr{let b₀ ← kem₂.keygen; let b₁ ← kem₂.keygen}[b₀.1 = b₁.1] := by
  rw [KEM.keyCollisionProb_eq_mul]
  exact mul_le_mul_left (secp256k1KEM_keygen_pk_eq_le hp hord hn f) _

/-- **ROM false-positive rate of scheme 3, with every term a number.**
`erc8441_scheme3_rom_falsePositiveRate_le` with the key-collision term replaced by `1 / (n - 1)`
and the SEC 2 facts supplied by `Secp256k1Sec2`. The statement covers an honest announcement made
for another honest recipient, with every ERC hash a random oracle. -/
theorem erc8441_scheme3_rom_falsePositiveRate_le_sec2 (spendingPubGen : ProbComp Secp256k1Point)
    (fuel : Nat) :
    romFalsePositiveRate Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
        spendingPubGen fuel ≤
      1 / ((Secp256k1.n - 1 : Nat) : ℝ) +
        (1 / 2 ^ 256 + 1 / 2 ^ 8 * (1 / 2 ^ 256 + 1 / 2 ^ 160)) := by
  have hn1 : ((Secp256k1.n - 1 : Nat) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt Secp256k1.n_prime.one_lt)
  have hk := secp256k1KEM_keyCollisionProb_le Secp256k1.p_prime secp256k1_pointOrderDividesN
    Secp256k1.n_prime xCoordBytes mlkem1024KEM
  have hreal := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.one_ne_top hn1) hk
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast] at hreal
  exact (erc8441_scheme3_rom_falsePositiveRate_le Secp256k1.p_prime secp256k1_pointOrderDividesN
    Secp256k1.n_prime spendingPubGen fuel).trans (add_le_add hreal le_rfl)

end Erc8441

/-- **CCA anonymity of the secp256k1 ‖ ML-KEM-1024 random-oracle hybrid, key-collision term
evaluated.** `mlkem1024_hybrid_ANO_CCA_Advantage_le` with `keyCollisionProb` replaced by
`1 / (n - 1)`, the secp256k1 public-key collision bound. The ML-KEM-1024 terms, `γ` and `δ₂`
stay open. -/
theorem mlkem1024_hybrid_ANO_CCA_Advantage_le_keyCollision (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (A : (secp256k1MLKEM1024HybridRO hp hord hn).ANO_CCA_Adversary)
    {qPre qPost qDpre : Nat} {γ δ₂ : ℝ≥0∞}
    (hq : KEM.MakesAtMostCombinerQueries (secp256k1KEM hp hord hn xCoordBytes) mlkem1024KEM
      (secp256k1PublicOfSecret hp hord) (fun dk => dk.ekPKE) A qPre qPost qDpre)
    (hγ : KEM.CtSpread mlkem1024KEM γ) (hδ : KEM.CorrectnessError mlkem1024KEM δ₂) :
    (secp256k1MLKEM1024HybridRO hp hord hn).ANO_CCA_Advantage KEM.hybridRuntime A ≤
      mlkem1024HybridAnoTerm hp hord hn A +
        2 * (1 / ((Secp256k1.n - 1 : Nat) : ℝ≥0∞) + qDpre * γ + δ₂ +
          (mlkem1024HybridIndTerm hp hord hn A +
            ((qPre + qPost : Nat) : ℝ≥0∞) / (Fintype.card SharedSecret : ℝ≥0∞)) +
          mlkem1024HybridUkgTerm hp hord hn (qPre + qPost) A) := by
  refine (mlkem1024_hybrid_ANO_CCA_Advantage_le hp hord hn A hq hγ hδ).trans ?_
  gcongr
  exact secp256k1KEM_keyCollisionProb_le hp hord hn xCoordBytes mlkem1024KEM

end PqStealth
