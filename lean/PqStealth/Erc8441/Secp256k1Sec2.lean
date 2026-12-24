import PqStealth.Erc8441.Secp256k1ScalarMul
import Mathlib.Tactic.Primality

/-!
# The SEC 2 facts about secp256k1

The secp256k1 development takes three facts about the SEC 2 constants as hypotheses: the field
prime `p` is prime (`hp`), every point is killed by `n` (`hord : PointOrderDividesN hp`), and the
group order `n` is prime (`hn`). This module proves all three.

* **Primality.** `Secp256k1.p_prime` and `Secp256k1.n_prime` are Lucas (Pratt) certificates
  checked by Mathlib's `primality` tactic: a primitive root of `q` and the prime factors of
  `q - 1`, recursively, for every prime `q ≥ 2¹⁰` in the tree. The witnesses were generated
  offline (python-flint and PARI/GP factorizations) and cross-checked numerically; the proof
  does not trust them: the kernel evaluates Mathlib's `lucasCheck` on every node.
* **Point count.** `generator_nsmul_n`: `n • G = 0`, evaluated by the kernel on the coordinate
  arithmetic of `Secp256k1ScalarMul` (`mulC`) and carried to Mathlib's `•` by `toXY_nsmul`. Since
  `n` is prime and `G ≠ 0`, `G` has order `n` (`addOrderOf_generator`), so `n` divides the number
  of points. The points inject into `Option (𝔽_p × Fin 2)` (`x` and the parity of `y`), so there
  are at most `2p + 1 < 3n` of them, hence `n` or `2n`. A point of order `2` would satisfy
  `y = 0`, so `x³ = -7`, which is impossible because `-7` is not a cube in `𝔽_p`
  (`(-7)^((p-1)/3) ≠ 1`, kernel-evaluated by `powMod`). So the group has exactly `n` points
  (`secp256k1_natCard_points`, cofactor 1) and `PointOrderDividesN` holds
  (`secp256k1_pointOrderDividesN`).

No `native_decide` is used: every evaluation is a kernel reduction (`decide +kernel`, or the
`lucasCheck` reflection inside `primality`).

## Main definitions

* `PqStealth.Erc8441.xParity`: a point as its `x` coordinate and the parity of its `y`
  coordinate; `none` for the identity.

## Main statements

* `PqStealth.Erc8441.Secp256k1.n_prime`: the secp256k1 group order `n` is prime (Lucas
  certificate).
* `PqStealth.Erc8441.Secp256k1.p_prime`: the secp256k1 field modulus `p = 2²⁵⁶ − 2³² − 977` is
  prime (Lucas certificate).
* `PqStealth.Erc8441.secp256k1_pointOrderDividesN`: the SEC 2 order fact: every point is killed
  by `n`.
* `PqStealth.Erc8441.secp256k1_natCard_points`: secp256k1 has exactly `n` points (cofactor 1).
* `PqStealth.Erc8441.addOrderOf_generator`: the generator has order `n`.
* `PqStealth.Erc8441.secp256k1_finite_points`: there are finitely many points.
* `PqStealth.Erc8441.xParity_injective`: a point is determined by `x` and the parity of `y`.
* `PqStealth.Erc8441.secp256k1_natCard_le`: there are at most `2p + 1` points.

## References

* [SEC2]: the secp256k1 constants `p` and `n` and the generator `G`.
-/

namespace PqStealth.Erc8441

/-! ## Primality of `p` and `n` -/

/-- The secp256k1 field modulus `p = 2²⁵⁶ − 2³² − 977` is prime (Lucas certificate). -/
theorem Secp256k1.p_prime : Nat.Prime Secp256k1.p := by
  unfold Secp256k1.p
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 7, 13441, 205115282021455665897114700593932402728804164701536103180137503955397371] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 29, 31, 7723, 132896956044521568488119, 255515944373312847190720520512484175977] },
    .lucas { root := 3, primeFactors := [2, 7, 11, 1627, 2657, 4423, 41201, 96557, 7240687, 107590001] },
    .lucas { root := 6, primeFactors := [2, 3, 22149492674086928081353] },
    .lucas { root := 5, primeFactors := [2, 3, 5323, 173378833005251801] },
    .lucas { root := 6, primeFactors := [2, 5, 2621, 24809, 13331831] },
    .lucas { root := 3, primeFactors := [2, 5, 7, 29, 53] },
    .lucas { root := 13, primeFactors := [2, 5, 971, 1373] },
    .lucas { root := 3, primeFactors := [2, 3, 1206781] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 20113] },
    .lucas { root := 2, primeFactors := [2, 101, 239] },
    .lucas { root := 3, primeFactors := [2, 5, 103] },
    .lucas { root := 6, primeFactors := [2, 7, 443] },
    .lucas { root := 10, primeFactors := [2, 3, 419] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 7] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 13] },
    .lucas { root := 5, primeFactors := [2, 3, 887] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 67] },
    .lucas { root := 3, primeFactors := [2, 83] },
    .lucas { root := 2, primeFactors := [2, 5, 131] },
    .lucas { root := 3, primeFactors := [2, 3, 271] },
    .lucas { root := 2, primeFactors := [2, 7] }])

/-- The secp256k1 group order `n` is prime (Lucas certificate). -/
theorem Secp256k1.n_prime : Nat.Prime Secp256k1.n := by
  unfold Secp256k1.n
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 149, 631, 107361793816595537, 174723607534414371449, 341948486974166000522343609283189] },
    .lucas { root := 2, primeFactors := [2, 3, 109, 29047611873442575647497758179] },
    .lucas { root := 2, primeFactors := [2, 293, 305873, 545358713, 297159362677] },
    .lucas { root := 3, primeFactors := [2, 17, 59, 4051, 120233, 44706919] },
    .lucas { root := 3, primeFactors := [2, 16699, 85831, 4681609] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 461, 1627771] },
    .lucas { root := 5, primeFactors := [2, 41, 59, 28181] },
    .lucas { root := 6, primeFactors := [2, 3, 797, 9349] },
    .lucas { root := 23, primeFactors := [2, 3, 97, 2011] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 29, 1871] },
    .lucas { root := 3, primeFactors := [2, 7, 2731] },
    .lucas { root := 3, primeFactors := [2, 7, 19, 113] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 2861] },
    .lucas { root := 2, primeFactors := [2, 5, 1409] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 23] },
    .lucas { root := 2, primeFactors := [2, 3, 19, 41] },
    .lucas { root := 10, primeFactors := [2, 3, 5] },
    .lucas { root := 2, primeFactors := [2, 5, 11, 13] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 67] },
    .lucas { root := 14, primeFactors := [2, 5, 11, 17] },
    .lucas { root := 3, primeFactors := [2, 11] }])

/-! ## Counting points -/

/-- There are finitely many points: a point is the identity or a pair of field elements. -/
theorem secp256k1_finite_points : Finite Secp256k1Point :=
  Finite.of_injective toXY toXY_injective

/-- A point as its `x` coordinate and the parity of its `y` coordinate; `none` for the
identity. -/
def xParity : Secp256k1Point → Option (Fp × Fin 2)
  | .zero => none
  | .some x y _ => some (x, ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩)

/-- A point is determined by `x` and the parity of `y` (the two roots of `y²` have opposite
parities because `p` is odd). -/
theorem xParity_injective : Function.Injective xParity := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · cases h
  · cases h
  · simp only [xParity, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨rfl, hpar⟩ := h
    have hy : y₂ = y₁ := eq_of_sq_eq_of_val_mod_two Secp256k1.p_prime
      (by rw [sq_eq_of_point h₁, sq_eq_of_point h₂]) hpar.symm
    subst hy
    rfl

/-- There are at most `2p + 1` points. -/
theorem secp256k1_natCard_le : Nat.card Secp256k1Point ≤ 2 * Secp256k1.p + 1 := by
  have h := Nat.card_le_card_of_injective xParity xParity_injective
  rw [Finite.card_option, Nat.card_prod, Nat.card_zmod, Nat.card_fin, mul_comm] at h
  exact h

/-- Kernel evaluation: `n · G` is the identity on coordinates. -/
theorem mulC_n_generator : mulC Secp256k1.n (toXY generator) = none := by
  decide +kernel

/-- **`n` kills the generator.** -/
theorem generator_nsmul_n :
    letI := pointGroup Secp256k1.p_prime
    Secp256k1.n • generator = 0 := by
  let _ := pointGroup Secp256k1.p_prime
  apply toXY_injective
  rw [toXY_nsmul Secp256k1.p_prime _ (by decide), mulC_n_generator]
  rfl

/-- **The generator has order `n`.** -/
theorem addOrderOf_generator :
    letI := pointGroup Secp256k1.p_prime
    addOrderOf generator = Secp256k1.n := by
  let _ := pointGroup Secp256k1.p_prime
  have : Fact (Nat.Prime Secp256k1.n) := ⟨Secp256k1.n_prime⟩
  exact addOrderOf_eq_prime generator_nsmul_n generator_ne_zero

/-- Kernel evaluation: `(-7)^((p-1)/3) ≠ 1` in `𝔽_p`, so `-7` is not a cube. -/
theorem powMod_neg_seven_ne_one :
    ((powMod (Secp256k1.p - 7) ((Secp256k1.p - 1) / 3) Secp256k1.p : Nat) : Fp) ≠ 1 := by
  decide +kernel

/-- `2 ≠ 0` in `𝔽_p`. -/
theorem two_ne_zero_fp : (2 : Fp) ≠ 0 := by
  decide +kernel

/-- `7 ≠ 0` in `𝔽_p`. -/
theorem seven_ne_zero_fp : (7 : Fp) ≠ 0 := by
  decide +kernel

/-- `-7` is not a cube in `𝔽_p`. -/
theorem cube_ne_neg_seven (x : Fp) : x ^ 3 ≠ -7 := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  intro hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h7 : (7 : Fp) = 0 := by
      rw [← neg_eq_zero, ← hx]
      ring
    exact absurd h7 seven_ne_zero_fp
  have hcast : ((Secp256k1.p - 7 : Nat) : Fp) = -7 := by
    rw [Nat.cast_sub (by decide), ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
  have hpow : (-7 : Fp) ^ ((Secp256k1.p - 1) / 3) = 1 := by
    rw [← hx, ← pow_mul, show 3 * ((Secp256k1.p - 1) / 3) = Secp256k1.p - 1 by decide,
      ZMod.pow_card_sub_one_eq_one hx0]
  apply powMod_neg_seven_ne_one
  rw [powMod_cast _ _ _ (by decide), hcast, hpow]

/-- **No point has order `2`.** A point with `P = -P` has `y = -y`, so `y = 0` and `x³ = -7`. -/
theorem addOrderOf_ne_two (P : Secp256k1Point) :
    letI := pointGroup Secp256k1.p_prime
    addOrderOf P ≠ 2 := by
  let _ := pointGroup Secp256k1.p_prime
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  intro h2
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at h2
    exact absurd h2 (by decide)
  have hPP : P + P = 0 := by
    rw [← two_nsmul, ← h2]
    exact addOrderOf_nsmul_eq_zero P
  have hneg : P = -P := eq_neg_of_add_eq_zero_left hPP
  rcases P with _ | ⟨x, y, hxy⟩
  · exact hP0 rfl
  · rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hneg
    have hy : y = -y := by
      have h := hneg.2
      simp only [WeierstrassCurve.Affine.negY, secp256k1Curve, zero_mul, sub_zero] at h
      exact h
    have hy0 : y = 0 := by
      have h2y : (2 : Fp) * y = 0 := by
        rw [two_mul]
        exact (eq_neg_iff_add_eq_zero.mp hy)
      rcases mul_eq_zero.mp h2y with h | h
      · exact absurd h two_ne_zero_fp
      · exact h
    apply cube_ne_neg_seven x
    have hs := sq_eq_of_point hxy
    rw [hy0] at hs
    linear_combination -hs

/-- **secp256k1 has exactly `n` points** (cofactor 1). -/
theorem secp256k1_natCard_points : Nat.card Secp256k1Point = Secp256k1.n := by
  let _ := pointGroup Secp256k1.p_prime
  have := secp256k1_finite_points
  have hdvd : Secp256k1.n ∣ Nat.card Secp256k1Point := by
    rw [← addOrderOf_generator]
    exact addOrderOf_dvd_natCard generator
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < Nat.card Secp256k1Point := Nat.card_pos
  have hlt : Secp256k1.n * k < Secp256k1.n * 3 := by
    rw [← hk]
    exact lt_of_le_of_lt secp256k1_natCard_le (by decide)
  have hk3 : k < 3 := Nat.lt_of_mul_lt_mul_left hlt
  interval_cases k
  · rw [mul_zero] at hk
    omega
  · rw [hk, mul_one]
  · exfalso
    have h2 : 2 ∣ Nat.card Secp256k1Point := ⟨Secp256k1.n, by rw [hk, mul_comm]⟩
    obtain ⟨P, hP⟩ := exists_prime_addOrderOf_dvd_card' 2 h2
    exact addOrderOf_ne_two P hP

/-- **The SEC 2 order fact.** Every point is killed by `n`. This discharges the `hord` hypothesis
of the secp256k1 development. -/
theorem secp256k1_pointOrderDividesN : PointOrderDividesN Secp256k1.p_prime := by
  let _ := pointGroup Secp256k1.p_prime
  intro P
  rw [← secp256k1_natCard_points]
  exact card_nsmul_eq_zero'

end PqStealth.Erc8441
