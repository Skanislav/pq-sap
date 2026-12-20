import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod

/-! Scratch check: the ciphertext-validation guard on the decapsulation path, on the real
Mathlib point type. The full `secp256k1KEM` cannot compile in this worktree (it needs
`ANOAssumption` and `Erc8441Concrete`), so this checks the `if` and the `simp` script only. -/

namespace PqStealth.Erc8441

/-- `y² = x³ + 7` over `𝔽_p`, with `p` the SEC 2 prime (copied from `Erc8441Concrete`). -/
def Secp256k1.p : ℕ := 115792089237316195423570985008687907853269984665640564039457584007908834671663

/-- The field of secp256k1. -/
abbrev Fp := ZMod Secp256k1.p

/-- The curve `y² = x³ + 7`. -/
def secp256k1Curve : WeierstrassCurve.Affine Fp := ⟨0, 0, 0, 0, 7⟩

/-- The points of the curve. -/
abbrev Secp256k1Point := secp256k1Curve.Point

/-- A decoded ciphertext point is valid when it is not the identity. -/
def ValidCiphertextPoint (P : Secp256k1Point) : Prop := P ≠ 0

/-- The identity is not a valid ciphertext point. -/
theorem identity_not_valid : ¬ ValidCiphertextPoint 0 := fun h => h rfl

open Classical in
/-- Decapsulation with the validation guard: `none` on an invalid point, else the secret. -/
noncomputable def guardedDecaps {K : Type} (f : Secp256k1Point → K) (c : Secp256k1Point) :
    Option K :=
  if ValidCiphertextPoint c then some (f c) else none

/-- Decapsulation rejects the identity. -/
theorem guardedDecaps_rejects_identity {K : Type} (f : Secp256k1Point → K) :
    guardedDecaps f 0 = none := by
  have h : ¬ ValidCiphertextPoint (0 : Secp256k1Point) := identity_not_valid
  simp only [guardedDecaps, h, ↓reduceIte]

/-- A valid point is accepted and decapsulates to `f`. -/
theorem guardedDecaps_accepts_valid {K : Type} (f : Secp256k1Point → K) (c : Secp256k1Point)
    (hc : ValidCiphertextPoint c) : guardedDecaps f c = some (f c) := by
  simp only [guardedDecaps, hc, ↓reduceIte]

end PqStealth.Erc8441
