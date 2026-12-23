import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import PqStealth.Erc8441.Erc8441Concrete
import PqStealth.Hybrid.EcdhKEM
import PqStealth.Hybrid.HybridKEM.FreeRiderCondition
import PqStealth.Hybrid.HybridKEM.Parallel
import PqStealth.Hybrid.HybridKEM.SumBound
import PqStealth.KEM.KEMAnonymity.Oracle
import PqStealth.Scheme.ANOAssumption

/-!
# The DH leg over secp256k1, from Mathlib's elliptic-curve points

The textbook DH KEM instantiated at the group of `𝔽_p`-points of `y² = x³ + 7` (Mathlib's
`WeierstrassCurve.Affine.Point`), with scalars `ZMod n`.

Guard A (ciphertext validity): encapsulation samples the ephemeral scalar uniformly from the
nonzero scalars, so the ciphertext `r • g` is never the identity; decapsulation rejects the
identity as a ciphertext (`none`), as a real secp256k1 decoder does. Generic `ecdhKEM` is
unchanged; this file defines its own secp256k1 KEM with these two changes.

What is proved here: the SEC 2 generator lies on the curve (kernel `decide`), the nonzero-scalar
sampler's support excludes `0`, the ciphertext is nonzero, and the three KEM properties hold for
this group.

What is taken as a hypothesis, because it is a fact about the SEC 2 constants that this file does
not prove:
* `hp : Nat.Prime p`: Mathlib's point group needs a field, and `p` is 256-bit.
* `hord : PointOrderDividesN hp`: every point has order dividing `n`. This is what makes `ZMod n`
  act on the points.
* `hn : Nat.Prime n`: the scalar field is a field, so `r • g = 0` with `r ≠ 0` forces `g = 0`.
  It also makes the nonzero-scalar sampler well defined.
None is an axiom: they are explicit hypotheses of every theorem below. This file does not check
them; `Secp256k1Sec2` proves all three.

Point validation is by type: a `Point` is the identity or a point satisfying the curve equation.
This file does not decode bytes; the 33-byte compressed encoding and its decoder are in
`Secp256k1Codec`.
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

/-- The generator is not the identity. -/
theorem generator_ne_zero : generator ≠ 0 := by
  unfold generator
  intro h
  cases h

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

/-- A uniform nonzero scalar: VCVio's enumeration sampler on the subtype `{x : ZMod n // x ≠ 0}`,
pushed to `ZMod n`. Under `Nat.Prime n` the subtype is nonempty. -/
noncomputable def nonzeroScalar (hn : Nat.Prime Secp256k1.n) : ProbComp (ZMod Secp256k1.n) :=
  haveI : Fact (Nat.Prime Secp256k1.n) := ⟨hn⟩
  haveI : Nonempty {x : ZMod Secp256k1.n // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  letI := SampleableType.subtype (ZMod Secp256k1.n) (· ≠ 0)
  Subtype.val <$> ($ᵗ {x : ZMod Secp256k1.n // x ≠ 0} : ProbComp {x : ZMod Secp256k1.n // x ≠ 0})

/-- Every sampled nonzero scalar is nonzero. -/
theorem nonzeroScalar_ne_zero (hn : Nat.Prime Secp256k1.n) {r : ZMod Secp256k1.n}
    (h : r ∈ support (nonzeroScalar hn)) : r ≠ 0 := by
  have : Fact (Nat.Prime Secp256k1.n) := ⟨hn⟩
  have : Nonempty {x : ZMod Secp256k1.n // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  let _ := SampleableType.subtype (ZMod Secp256k1.n) (· ≠ 0)
  simp only [nonzeroScalar, support_map, Set.mem_image, support_uniformSample,
    Set.mem_univ, true_and] at h
  obtain ⟨x, rfl⟩ := h
  exact x.2

/-- A nonzero scalar times the generator is not the identity: `r • g = 0` with `r ≠ 0` forces
`g = 0` in a group where the scalar field is a field. -/
theorem smul_generator_ne_zero (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n) {r : ZMod Secp256k1.n} (hr : r ≠ 0) :
    letI := pointGroup hp
    letI := scalarModule hp hord
    r • generator ≠ (0 : Secp256k1Point) := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  have : Fact (Nat.Prime Secp256k1.n) := ⟨hn⟩
  intro h
  exact generator_ne_zero ((smul_eq_zero.mp h).resolve_left hr)

/-- The textbook DH KEM over secp256k1 with guard A: secret `ZMod n`, public key `sk • g`;
encapsulation samples a nonzero `r` and returns `r • g` with shared secret `f (r • pk)`;
decapsulation rejects the identity ciphertext and otherwise returns `f (sk • c)`. -/
noncomputable def secp256k1KEM {K : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K) :
    KEM Secp256k1Point (ZMod Secp256k1.n) Secp256k1Point K :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  { keygen := do
      let sk ← nonzeroScalar hn
      pure (sk • generator, sk)
    encaps := fun pk => do
      let r ← nonzeroScalar hn
      pure (r • generator, f (r • pk))
    decaps := fun sk c => pure (if c = 0 then none else some (f (sk • c))) }
/-- The viewing public key generated by keygen is nonidentity on its support. -/
theorem secp256k1KEM_publicKey_ne_zero {K : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (f : Secp256k1Point → K) {pk : Secp256k1Point} {sk : ZMod Secp256k1.n}
    (h : (pk, sk) ∈ support (secp256k1KEM hp hord hn f).keygen) : pk ≠ 0 := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  simp only [secp256k1KEM, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, Prod.mk.injEq] at h
  obtain ⟨r, hr, hpk, _⟩ := h
  have hr0 : r ≠ 0 := nonzeroScalar_ne_zero hn hr
  rw [hpk]
  exact smul_generator_ne_zero hp hord hn hr0


/-- The secp256k1 DH leg's ciphertext marginal does not depend on the recipient key. -/
theorem secp256k1KEM_freeRider {K : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K) :
    CiphertextFreeRider (secp256k1KEM hp hord hn f) := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  intro _ pk pk'
  simp only [secp256k1KEM, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

/-- Honest decapsulation recovers the encapsulated secret on the secp256k1 DH leg. -/
theorem secp256k1KEM_correctOnSupport {K : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K) :
    (secp256k1KEM hp hord hn f).CorrectOnSupport := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  intro pk sk hks c k hck kOpt hkOpt
  have hpk : sk • generator = pk := by
    simp only [secp256k1KEM, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff, Prod.mk.injEq] at hks
    obtain ⟨r, _, hpk, hsk⟩ := hks
    rw [hsk, hpk]
  simp only [secp256k1KEM, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    Prod.mk.injEq] at hck hkOpt
  obtain ⟨r, hr, hc, hk⟩ := hck
  have hr0 : r ≠ 0 := nonzeroScalar_ne_zero hn hr
  have hne : r • generator ≠ (0 : Secp256k1Point) := smul_generator_ne_zero hp hord hn hr0
  subst hc hk hpk
  simp only [hne, ↓reduceIte] at hkOpt
  rw [hkOpt, smul_comm]

/-- The hybrid collapse theorem with the first leg fixed to the secp256k1 DH KEM. Its inputs are
the SEC 2 facts (`hp`, `hord`, `hn`, proved in `Secp256k1Sec2`) and the ML-KEM-768 ANO-CCA term
on the right, which is not bounded. -/
theorem secp256k1_hybrid768_anonAdvantage_le_anoCca {K : Type}
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (f : Secp256k1Point → K)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (combine : Secp256k1Point → EncapsulationKey mlkem768 mlkem768Encoding → Secp256k1Point →
      Ciphertext mlkem768 mlkem768Encoding → K → SharedSecret → SharedSecret)
    (adv : StealthScheme.UnlinkAdv
      (Secp256k1Point × EncapsulationKey mlkem768 mlkem768Encoding)
      (Secp256k1Point × Ciphertext mlkem768 mlkem768Encoding)) :
    hybrid768AnonAdvantage (secp256k1KEM hp hord hn f) viewingPublicOfSecret
      encapsulationPublicOfSecret combine adv ≤
      KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        ((KEM.unlinkToANO (KEM.redAdv₂ (secp256k1KEM hp hord hn f) adv)).toANO_CCA
          (K := SharedSecret)) :=
  hybrid768_anonAdvantage_le_anoCca (secp256k1KEM hp hord hn f) viewingPublicOfSecret
    encapsulationPublicOfSecret combine (secp256k1KEM_freeRider hp hord hn f) adv

end PqStealth.Erc8441
