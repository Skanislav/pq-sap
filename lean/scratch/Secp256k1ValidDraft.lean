import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod

/-! Scratch check: the curve part of the #69 secp256k1 file with the ciphertext validation added.
The constants are copied from `PqStealth/Erc8441Concrete.lean` (lines 39 and 43 at `29820e0`). -/

namespace PqStealth.Erc8441

/-- The SEC 2 field prime (copied from `Erc8441Concrete`). -/
def Secp256k1.p : ℕ := 115792089237316195423570985008687907853269984665640564039457584007908834671663

/-- The SEC 2 group order (copied from `Erc8441Concrete`). -/
def Secp256k1.n : ℕ := 115792089237316195423570985008687907852837564279074904382605163141518161494337

/-- The field `𝔽_p` of secp256k1. -/
abbrev Fp := ZMod Secp256k1.p

/-- `y² = x³ + 7` over `𝔽_p`. -/
def secp256k1Curve : WeierstrassCurve.Affine Fp := ⟨0, 0, 0, 0, 7⟩

/-- The SEC 2 generator, x-coordinate. -/
def generatorX : Fp :=
  55066263022277343669578718895168534326250603453777594175500187360389116729240

/-- The SEC 2 generator, y-coordinate. -/
def generatorY : Fp :=
  32670510020758816978083085130507043184471273380659243275938904335757337482424

/-- The SEC 2 generator satisfies the curve equation. -/
theorem generator_equation : secp256k1Curve.Equation generatorX generatorY := by
  rw [WeierstrassCurve.Affine.equation_iff]
  decide +kernel

/-- The SEC 2 generator is nonsingular (`∂/∂y = 2y ≠ 0`). -/
theorem generator_nonsingular : secp256k1Curve.Nonsingular generatorX generatorY := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨generator_equation, Or.inr ?_⟩
  decide +kernel

/-- The group of `𝔽_p`-points of secp256k1. -/
abbrev Secp256k1Point := secp256k1Curve.Point

/-- The generator as a point. -/
def generator : Secp256k1Point :=
  .some generatorX generatorY generator_nonsingular

/-- A decoded ciphertext point is valid when it is not the identity. The curve equation and
nonsingularity already hold by the type of `Point`. The identity must be rejected: the DH shared
secret of `0` is `f 0` for every recipient key, so accepting it hands the attacker a fixed key. -/
def ValidCiphertextPoint (P : Secp256k1Point) : Prop := P ≠ 0

/-- The identity is not a valid ciphertext point. -/
theorem identity_not_valid : ¬ ValidCiphertextPoint 0 := fun h => h rfl

/-- The generator is a valid ciphertext point. -/
theorem generator_valid : ValidCiphertextPoint generator :=
  WeierstrassCurve.Affine.Point.some_ne_zero generator_nonsingular

end PqStealth.Erc8441
