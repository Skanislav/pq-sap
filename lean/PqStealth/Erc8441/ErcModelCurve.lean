import ERC8441.Proof.Basic
import EthLib.Cryptography.Proofs.Secp256k1.Order

/-!
# The curve arithmetic of the ERC-8441 Lean package is the secp256k1 group law

The Lean package in the assets of ERC-8441 (`ERC8441`, required in `lakefile.toml`) computes on
pairs of natural numbers and has no dependencies, so it does not prove that its `add` and `mul`
form a group. This module proves it: on points of the curve they are Mathlib's `+` and `•` for
EthLib's `curve`, and the package's decoder accepts the encoding of every affine point.

## Main definitions

* `PqStealth.Erc8441.ErcModel.coords`: a Mathlib point as a point of the ERC package.

## Main statements

* `PqStealth.Erc8441.ErcModel.add_coords`: `ERC8441.add` computes `P + Q`.
* `PqStealth.Erc8441.ErcModel.mul_coords`: `ERC8441.mul` computes `k • P`, for every `k`.
* `PqStealth.Erc8441.ErcModel.exists_mul_G`: `k·G` is an affine point for every valid scalar `k`.
* `PqStealth.Erc8441.ErcModel.decompress_compress`: the decoder inverts the encoder on every
  affine point.

## References

* [SEC1]: the compressed point encoding.
* [SEC2]: the secp256k1 constants.
-/

namespace PqStealth.Erc8441.ErcModel

open EthLib.Cryptography.Secp256k1 WeierstrassCurve.Affine

/-- The field of secp256k1. -/
abbrev K := ZMod Fp.modulus

theorem p_eq : ERC8441.p = Fp.modulus := rfl

theorem n_eq : ERC8441.n = Fn.modulus := rfl

/-! ## Field arithmetic on natural numbers -/

/-- `ERC8441.powMod` computes powers modulo `m`. -/
theorem natCast_powMod (m b e : Nat) :
    ((ERC8441.powMod b e m : Nat) : ZMod m) = (b : ZMod m) ^ e := by
  induction e using Nat.strong_induction_on generalizing b with
  | _ e ih =>
    unfold ERC8441.powMod
    split_ifs with h0 h1
    · rw [h0, pow_zero, ZMod.natCast_mod, Nat.cast_one]
    · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ih (e / 2) (by omega),
        ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← pow_mul, ← pow_succ']
      congr 1
      omega
    · rw [ih (e / 2) (by omega), ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← pow_mul]
      congr 1
      omega

theorem powMod_lt {m : Nat} (hm : 0 < m) (b e : Nat) : ERC8441.powMod b e m < m := by
  induction e using Nat.strong_induction_on generalizing b with
  | _ e ih =>
    unfold ERC8441.powMod
    split_ifs
    · exact Nat.mod_lt _ hm
    · exact Nat.mod_lt _ hm
    · exact ih (e / 2) (by omega) _

/-- `ERC8441.inv` is the field inverse. -/
theorem natCast_inv (a : Nat) : ((ERC8441.inv a : Nat) : K) = (a : K)⁻¹ := by
  unfold ERC8441.inv
  rw [p_eq, natCast_powMod]
  by_cases ha : (a : K) = 0
  · rw [ha, inv_zero, zero_pow (by decide)]
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show Fp.modulus - 2 + 1 = Fp.modulus - 1 by decide,
      ZMod.pow_card_sub_one_eq_one ha]

/-- Subtraction as the package writes it: `a + p - b`. -/
theorem natCast_add_sub (a b : Nat) (h : b ≤ Fp.modulus) :
    ((a + Fp.modulus - b : Nat) : K) = a - b := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

/-! ## The group law -/

/-- A Mathlib point as a point of the ERC package. -/
def coords : curve.Point → ERC8441.Point
  | .zero => none
  | .some x y _ => some (x.val, y.val)

theorem coords_zero : coords 0 = none := rfl

theorem coords_eq_some {P : curve.Point} {Q : Nat × Nat} (h : coords P = some Q) :
    ∃ x y hxy, P = .some x y hxy ∧ Q = (x.val, y.val) := by
  cases P with
  | zero => cases h
  | some x y hxy =>
    cases h
    exact ⟨x, y, hxy, rfl, rfl⟩

/-- The test for opposite points in `ERC8441.add`. -/
theorem opposite_iff (x₁ y₁ x₂ y₂ : K) :
    (x₁.val = x₂.val ∧ (y₁.val + y₂.val) % ERC8441.p = 0) ↔
      (x₁ = x₂ ∧ y₁ = curve.negY x₂ y₂) := by
  rw [negY_eq, p_eq, ← ZMod.val_add, ZMod.val_eq_zero, ← eq_neg_iff_add_eq_zero,
    (ZMod.val_injective _).eq_iff]

/-- **`ERC8441.add` is the group law.** -/
theorem add_coords (P Q : curve.Point) : ERC8441.add (coords P) (coords Q) = coords (P + Q) := by
  cases P with
  | zero => exact congrArg coords (zero_add Q).symm
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact congrArg coords (add_zero (Point.some x₁ y₁ h₁)).symm
    | some x₂ y₂ h₂ =>
      simp only [coords, ERC8441.add]
      by_cases hxy : x₁ = x₂ ∧ y₁ = curve.negY x₂ y₂
      · rw [ite_eq_left ((opposite_iff x₁ y₁ x₂ y₂).2 hxy), Point.add_of_Y_eq hxy.1 hxy.2]
      · rw [ite_eq_right (fun h => hxy ((opposite_iff x₁ y₁ x₂ y₂).1 h)), Point.add_some hxy]
        have hx₁ := (ZMod.val_lt x₁).le
        have hx₂ := (ZMod.val_lt x₂).le
        have hy₁ := (ZMod.val_lt y₁).le
        set lam : Nat := if x₁.val = x₂.val then
            3 * x₁.val * x₁.val * ERC8441.inv (2 * y₁.val) % ERC8441.p
          else (y₂.val + ERC8441.p - y₁.val) * ERC8441.inv (x₂.val + ERC8441.p - x₁.val) %
            ERC8441.p with hlam
        have hslope : ((lam : Nat) : K) = curve.slope x₁ x₂ y₁ y₂ := by
          rw [hlam]
          by_cases hx : x₁ = x₂
          · have hy : y₁ ≠ curve.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
            rw [ite_eq_left (congrArg ZMod.val hx), slope_of_Y_ne hx hy, p_eq, ZMod.natCast_mod,
              Nat.cast_mul, natCast_inv, negY_eq, div_eq_mul_inv]
            simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, curve]
            congr 1
            · ring
            · congr 1
              ring
          · rw [ite_eq_right (fun h => hx (ZMod.val_injective _ h)), slope_of_X_ne hx, p_eq,
              ZMod.natCast_mod, Nat.cast_mul, natCast_inv, natCast_add_sub _ _ hy₁,
              natCast_add_sub _ _ hx₁]
            simp only [ZMod.natCast_zmod_val]
            rw [← div_eq_mul_inv, ← neg_sub y₁ y₂, ← neg_sub x₁ x₂, neg_div_neg_eq]
        have hx₃ : (lam * lam + 2 * ERC8441.p - x₁.val - x₂.val) % ERC8441.p =
            (curve.addX x₁ x₂ (curve.slope x₁ x₂ y₁ y₂)).val := by
          rw [p_eq, ← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          refine congrArg ZMod.val ?_
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, ZMod.natCast_zmod_val, hslope,
            addX, curve]
          ring
        rw [hx₃]
        have hle := (ZMod.val_lt (curve.addX x₁ x₂ (curve.slope x₁ x₂ y₁ y₂))).le
        refine congrArg some (Prod.ext rfl ?_)
        dsimp only
        rw [p_eq, ← ZMod.val_natCast, natCast_add_sub _ _ hy₁, Nat.cast_mul,
          natCast_add_sub _ _ hle, hslope]
        refine congrArg ZMod.val ?_
        simp only [ZMod.natCast_zmod_val, addY, negAddY, negY_eq]
        ring

/-- **`ERC8441.mul` is scalar multiplication**, for every natural number `k`. -/
theorem mul_coords (k : Nat) (P : curve.Point) : ERC8441.mul k (coords P) = coords (k • P) := by
  induction k using Nat.strong_induction_on generalizing P with
  | _ k ih =>
    unfold ERC8441.mul
    split_ifs with h0 h1
    · rw [h0, zero_nsmul, coords_zero]
    · rw [add_coords, ih (k / 2) (by omega), add_coords, ← two_nsmul, ← mul_nsmul',
        ← succ_nsmul', show k / 2 * 2 + 1 = k by omega]
    · rw [add_coords, ih (k / 2) (by omega), ← two_nsmul, ← mul_nsmul',
        show k / 2 * 2 = k by omega]

/-- The generator of the ERC package, as a Mathlib point. -/
def g : curve.Point :=
  .some 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    (nonsingular_of (by decide +kernel))

theorem coords_g : coords g = ERC8441.G := by decide +kernel

theorem mul_G (k : Nat) : ERC8441.mul k ERC8441.G = coords (k • g) := by
  rw [← coords_g, mul_coords]

/-- The generator has order `n`. -/
theorem addOrderOf_g : addOrderOf g = ERC8441.n :=
  haveI : Fact (Nat.Prime ERC8441.n) := ⟨Fn.modulus_prime⟩
  addOrderOf_eq_prime (nsmul_order g) (fun h => nomatch h)

/-- `k·G` is an affine point for every valid scalar `k`. -/
theorem exists_mul_G {k : Nat} (hk : ERC8441.scalar_valid k) :
    ∃ Q, ERC8441.mul k ERC8441.G = some Q := by
  rw [mul_G]
  cases h : k • g with
  | zero =>
    have := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [addOrderOf_g] at this
    exact absurd (Nat.le_of_dvd hk.1 this) (by have := hk.2; omega)
  | some x y hxy => exact ⟨_, rfl⟩

/-! ## The compressed encoding -/

/-- The package's square root finds the root with the parity of the tag. -/
theorem sqrt_of_parity_eq {c : Nat} {y : K} (hc : (c : K) = y * y) {tag : UInt8}
    (ht : tag.toNat % 2 = y.val % 2) : ERC8441.sqrt_of_parity c tag = y.val := by
  have hr : (ERC8441.powMod c ((ERC8441.p + 1) / 4) ERC8441.p : K) *
      (ERC8441.powMod c ((ERC8441.p + 1) / 4) ERC8441.p : K) = y * y := by
    rw [p_eq, natCast_powMod, hc, ← pow_two y, ← pow_mul, ← pow_add,
      show 2 * ((Fp.modulus + 1) / 4) + 2 * ((Fp.modulus + 1) / 4) = Fp.modulus + 1 by decide,
      pow_succ, ZMod.pow_card, pow_two]
  have hlt : ERC8441.powMod c ((ERC8441.p + 1) / 4) ERC8441.p < Fp.modulus :=
    powMod_lt (by decide) _ _
  unfold ERC8441.sqrt_of_parity
  dsimp only
  generalize ERC8441.powMod c ((ERC8441.p + 1) / 4) ERC8441.p = r at hr hlt ⊢
  have hv : ((r : K)).val = r := ZMod.val_cast_of_lt hlt
  have hodd : Fp.modulus % 2 = 1 := by decide
  have hy := ZMod.val_lt y
  rw [p_eq, ht]
  rcases mul_self_eq_mul_self_iff.mp hr with h | h
  · rw [h] at hv
    rw [ite_eq_left (by rw [hv]), hv]
  · by_cases h0 : y = 0
    · rw [h, h0, neg_zero] at hv
      rw [h0, ← hv, ite_eq_left rfl]
    · have : NeZero y := ⟨h0⟩
      rw [h, ZMod.val_neg_of_ne_zero] at hv
      rw [ite_eq_right (by omega)]
      omega

/-- What makes the decoder return `(x, y)`. -/
theorem decompress_cons {tag : UInt8} {xs : ERC8441.Bytes} {x y : Nat}
    (hx : ERC8441.u256be xs = x)
    (hy : ERC8441.sqrt_of_parity ((x * x * x + 7) % ERC8441.p) tag = y)
    (h : xs.length = 32 ∧ (tag = 2 ∨ tag = 3) ∧ x < ERC8441.p ∧ y < ERC8441.p ∧
      y * y % ERC8441.p = (x * x * x + 7) % ERC8441.p ∧ ERC8441.compress (x, y) = tag :: xs) :
    ERC8441.decompress (tag :: xs) = some (x, y) := by
  subst hx hy
  exact ite_eq_left h

/-- **The decoder accepts the encoding of every affine point.** -/
theorem decompress_compress {P : curve.Point} {Q : Nat × Nat} (h : coords P = some Q) :
    ERC8441.decompress (ERC8441.compress Q) = some Q := by
  obtain ⟨x, y, hxy, -, rfl⟩ := coords_eq_some h
  have heq := (EthLib.Cryptography.Secp256k1.equation_iff x y).1 hxy.1
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hbe : ERC8441.u256be (ERC8441.be 32 x.val) = x.val := by
    rw [ERC8441.u256be_be, Nat.mod_eq_of_lt (hx.trans (by decide))]
  have htag : (UInt8.ofNat (2 + y.val % 2)).toNat = 2 + y.val % 2 := by
    rw [UInt8.toNat_ofNat']
    omega
  have hc : (((x.val * x.val * x.val + 7) % ERC8441.p : Nat) : K) = y * y := by
    rw [p_eq, ZMod.natCast_mod, heq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  have hsqrt := sqrt_of_parity_eq hc (tag := UInt8.ofNat (2 + y.val % 2)) (by omega)
  refine decompress_cons hbe hsqrt ⟨ERC8441.be_length _ _, ?_, hx, hy, ?_, rfl⟩
  · rcases Nat.mod_two_eq_zero_or_one y.val with h2 | h2 <;> rw [h2]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast, ZMod.val_mul, p_eq, Nat.mod_mod] at hv
    rw [p_eq]
    exact hv.symm

end PqStealth.Erc8441.ErcModel
