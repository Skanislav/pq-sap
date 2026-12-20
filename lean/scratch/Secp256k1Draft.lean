import PqStealth.EcdhKEM
import PqStealth.ANOAssumption
import PqStealth.Erc8441Concrete
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# The DH leg over secp256k1, from Mathlib's elliptic-curve points

`ecdhKEM` instantiated at the group of `𝔽_p`-points of `y² = x³ + 7` (Mathlib's
`WeierstrassCurve.Affine.Point`), with scalars `ZMod n`.

What is proved here: the SEC 2 generator lies on the curve (kernel `decide`), and the three
`ecdhKEM` lemmas specialise to this group.

What is taken as a hypothesis, because it is a fact about the SEC 2 constants that this file does
not prove:
* `hp : Nat.Prime p`: Mathlib's point group needs a field, and `p` is 256-bit.
* `hord : PointOrderDividesN hp`: every point has order dividing `n`. This is what makes `ZMod n`
  act on the points; for secp256k1 it holds because the group has prime order `n` (cofactor 1).
Neither is an axiom: they are explicit hypotheses of every theorem below, so nothing here hides
them. They are satisfiable only if the SEC 2 facts hold, which this file does not check.

Point validation is by type: a `Point` is the identity or a point satisfying the curve equation.
Decoding bytes to a `Point` is not modelled, so the 33-byte compressed encoding and its rejection
rules are out of scope here. The identity is a legal ciphertext in this model.
-/

open PqStealth.Erc8441
open MLKEM MLKEM.Concrete

namespace PqStealth.Erc8441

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

instance : NeZero Secp256k1.n := ⟨by decide⟩

/-- The point group, from primality of `p` (Mathlib's group law needs a field). -/
@[reducible] noncomputable def pointGroup (hp : Nat.Prime Secp256k1.p) :
    AddCommGroup Secp256k1Point :=
  haveI : Fact (Nat.Prime Secp256k1.p) := ⟨hp⟩
  inferInstance

/-- The SEC 2 fact that every point is killed by `n` (the group has prime order `n`, cofactor 1).
Stated here as a proposition; this file does not prove it. -/
def PointOrderDividesN (hp : Nat.Prime Secp256k1.p) : Prop :=
  letI := pointGroup hp
  ∀ P : Secp256k1Point, Secp256k1.n • P = 0

/-- `ZMod n` acts on the points. -/
@[reducible] noncomputable def scalarModule (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) :
    @Module (ZMod Secp256k1.n) Secp256k1Point _ (pointGroup hp).toAddCommMonoid :=
  letI := pointGroup hp
  AddCommGroup.zmodModule (n := Secp256k1.n) (show ∀ P : Secp256k1Point, Secp256k1.n • P = 0 from hord)

/-- The textbook DH KEM over secp256k1: secret `ZMod n`, public key and ciphertext points, and
shared secret `f (r • pk)` for a key-derivation map `f` on points. -/
noncomputable def secp256k1KEM {K : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (f : Secp256k1Point → K) :
    KEM Secp256k1Point (ZMod Secp256k1.n) Secp256k1Point K :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  KEM.ecdhKEM (ZMod Secp256k1.n) Secp256k1Point K generator f

/-- The secp256k1 DH leg's ciphertext marginal does not depend on the recipient key. -/
theorem secp256k1KEM_freeRider {K : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (f : Secp256k1Point → K) :
    CiphertextFreeRider (secp256k1KEM hp hord f) :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  KEM.ecdhKEM_freeRider generator f

/-- Honest decapsulation recovers the encapsulated secret on the secp256k1 DH leg. -/
theorem secp256k1KEM_correctOnSupport {K : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (f : Secp256k1Point → K) :
    (secp256k1KEM hp hord f).CorrectOnSupport :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  KEM.ecdhKEM_correctOnSupport generator f

/-- The hybrid collapse theorem with the first leg fixed to the secp256k1 DH KEM. The only
unproved inputs are the two SEC 2 facts (`hp`, `hord`) and the ML-KEM-768 ANO-CCA term on the
right. -/
theorem secp256k1_hybrid768_anonAdvantage_le_anoCca {K : Type}
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (f : Secp256k1Point → K)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (combine : Secp256k1Point → EncapsulationKey mlkem768 mlkem768Encoding → Secp256k1Point →
      Ciphertext mlkem768 mlkem768Encoding → K → SharedSecret → SharedSecret)
    (adv : StealthScheme.UnlinkAdv
      (Secp256k1Point × EncapsulationKey mlkem768 mlkem768Encoding)
      (Secp256k1Point × Ciphertext mlkem768 mlkem768Encoding)) :
    hybrid768AnonAdvantage (secp256k1KEM hp hord f) viewingPublicOfSecret
      encapsulationPublicOfSecret combine adv ≤
      KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        ((KEM.unlinkToANO (KEM.redAdv₂ (secp256k1KEM hp hord f) adv)).toANO_CCA
          (K := SharedSecret)) :=
  hybrid768_anonAdvantage_le_anoCca (secp256k1KEM hp hord f) viewingPublicOfSecret
    encapsulationPublicOfSecret combine (secp256k1KEM_freeRider hp hord f) adv

end PqStealth.Erc8441
