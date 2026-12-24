import PqStealth.Erc8441.Secp256k1Codec

/-!
# Evaluable secp256k1 point arithmetic

Mathlib's group law on `Secp256k1Point` divides in `ZMod p` through its extended-gcd inverse,
which neither the kernel nor the compiler is meant to run on 256-bit inputs. This module
restates the same affine formulas on coordinate pairs, with the field inverse computed by
Fermat's little theorem (`powMod`), and proves that the restated addition and double-and-add
scalar multiplication agree with Mathlib's `+` and `•` (under `Nat.Prime p`, the hypothesis that
gives Mathlib's group law its field).

The coordinate functions are what the vector replay evaluates; the bridge theorems carry each
replayed value back to a statement about Mathlib points.

## Main definitions

* `PqStealth.Erc8441.mulC`: scalar multiplication on coordinates, for scalars `< 2^256`.
* `PqStealth.Erc8441.addC`: Mathlib's affine addition on coordinates.
* `PqStealth.Erc8441.toXY`: the coordinates of a point.

## Main statements

* `PqStealth.Erc8441.toXY_nsmul`: under `Nat.Prime p`, `mulC` computes Mathlib's `k • P` for
  `k < 2^256`.
* `PqStealth.Erc8441.toXY_add`: under `Nat.Prime p`, `addC` computes Mathlib's `P + Q`.
-/

namespace PqStealth.Erc8441

open WeierstrassCurve.Affine

/-- The field inverse by Fermat's little theorem: `a ^ (p - 2)`, with `0 ↦ 0`. -/
def fpInv (a : Fp) : Fp := ((powMod a.val (Secp256k1.p - 2) Secp256k1.p : Nat) : Fp)

theorem fpInv_eq (hp : Nat.Prime Secp256k1.p) (a : Fp) : fpInv a = a⁻¹ := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨hp⟩
  unfold fpInv
  rw [powMod_cast _ _ _ (by decide), ZMod.natCast_zmod_val]
  by_cases ha : a = 0
  · rw [ha, inv_zero, zero_pow (by decide)]
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show Secp256k1.p - 2 + 1 = Secp256k1.p - 1 by decide,
      ZMod.pow_card_sub_one_eq_one ha]

/-- Affine coordinates of a point; `none` for the identity. -/
abbrev XY := Option (Fp × Fp)

/-- The coordinates of a point. -/
def toXY : Secp256k1Point → XY
  | .zero => none
  | .some x y _ => some (x, y)

theorem toXY_injective : Function.Injective toXY := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · cases h
  · cases h
  · cases h
    rfl

theorem eq_of_map_toXY {a b : Option Secp256k1Point} (h : a.map toXY = b.map toXY) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · cases h
  · cases h
  · exact congrArg some (toXY_injective (Option.some.inj h))

/-- Mathlib's `slope` with the division replaced by `fpInv`. -/
def slopeC (x₁ x₂ y₁ y₂ : Fp) : Fp :=
  if x₁ = x₂ then
    if y₁ = secp256k1Curve.negY x₂ y₂ then 0
    else (3 * x₁ ^ 2 + 2 * secp256k1Curve.a₂ * x₁ + secp256k1Curve.a₄ - secp256k1Curve.a₁ * y₁) *
      fpInv (y₁ - secp256k1Curve.negY x₁ y₁)
  else (y₁ - y₂) * fpInv (x₁ - x₂)

theorem slopeC_eq (hp : Nat.Prime Secp256k1.p) (x₁ x₂ y₁ y₂ : Fp) :
    haveI : Fact (Nat.Prime Secp256k1.p) := ⟨hp⟩
    slopeC x₁ x₂ y₁ y₂ = secp256k1Curve.slope x₁ x₂ y₁ y₂ := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨hp⟩
  unfold slopeC WeierstrassCurve.Affine.slope
  simp only [div_eq_mul_inv, fpInv_eq hp]

/-- Mathlib's affine addition on coordinates. -/
def addC : XY → XY → XY
  | none, Q => Q
  | some P, none => some P
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ ∧ y₁ = secp256k1Curve.negY x₂ y₂ then none
    else some (secp256k1Curve.addX x₁ x₂ (slopeC x₁ x₂ y₁ y₂),
      secp256k1Curve.addY x₁ x₂ y₁ (slopeC x₁ x₂ y₁ y₂))

/-- Under `Nat.Prime p`, `addC` computes Mathlib's `P + Q`. -/
theorem toXY_add (hp : Nat.Prime Secp256k1.p) (P Q : Secp256k1Point) :
    letI := pointGroup hp
    toXY (P + Q) = addC (toXY P) (toXY Q) := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨hp⟩
  show toXY (Point.add P Q) = _
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  · show toXY (Point.add _ _) = addC (some (x₁, y₁)) (some (x₂, y₂))
    by_cases hxy : x₁ = x₂ ∧ y₁ = secp256k1Curve.negY x₂ y₂
    · simp only [Point.add, addC, hxy]
      rfl
    · simp only [Point.add, addC, hxy, ↓reduceDIte, ↓reduceIte, slopeC_eq hp]
      rfl

/-- Right-to-left double-and-add on coordinates, with a fuel bound. -/
def mulAuxC : Nat → Nat → XY → XY → XY
  | 0, _, _, acc => acc
  | f + 1, k, b, acc =>
    if k = 0 then acc
    else mulAuxC f (k / 2) (addC b b) (if k % 2 = 1 then addC acc b else acc)

/-- Scalar multiplication on coordinates, for scalars `< 2^256`. -/
def mulC (k : Nat) (P : XY) : XY := mulAuxC 256 k P none

theorem mulAuxC_toXY (hp : Nat.Prime Secp256k1.p) :
    letI := pointGroup hp
    ∀ (f k : Nat) (B A : Secp256k1Point), k < 2 ^ f →
      mulAuxC f k (toXY B) (toXY A) = toXY (A + k • B) := by
  let _ := pointGroup hp
  intro f
  induction f with
  | zero =>
    intro k B A hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [zero_nsmul, add_zero]
    rfl
  | succ f ih =>
    intro k B A hk
    unfold mulAuxC
    split_ifs with h0 h1
    · subst h0
      rw [zero_nsmul, add_zero]
    · rw [← toXY_add hp, ← toXY_add hp, ih (k / 2) (B + B) (A + B) (by omega)]
      have hk : k = k / 2 + k / 2 + 1 := by omega
      conv_rhs => rw [hk]
      rw [add_nsmul, add_nsmul, nsmul_add, one_nsmul]
      congr 1
      abel
    · rw [← toXY_add hp, ih (k / 2) (B + B) A (by omega)]
      have hk : k = k / 2 + k / 2 := by omega
      conv_rhs => rw [hk]
      rw [add_nsmul, nsmul_add]

/-- **Scalar multiplication bridge.** `mulC` computes Mathlib's `k • P` for `k < 2^256`. -/
theorem toXY_nsmul (hp : Nat.Prime Secp256k1.p) (k : Nat) (hk : k < 2 ^ 256)
    (P : Secp256k1Point) :
    letI := pointGroup hp
    toXY (k • P) = mulC k (toXY P) := by
  let _ := pointGroup hp
  have h := mulAuxC_toXY hp 256 k P 0 hk
  rw [zero_add] at h
  exact h.symm

/-- The `x` coordinate as 32 big-endian bytes; the identity has none. -/
def xBytesC : XY → Option ByteArray := Option.map fun xy => fpBytes xy.1

end PqStealth.Erc8441
