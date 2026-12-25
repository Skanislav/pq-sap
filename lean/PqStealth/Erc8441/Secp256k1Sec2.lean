import PqStealth.Erc8441.Secp256k1ScalarMul
import EthLib.Cryptography.Proofs.Secp256k1.Order

/-!
# The SEC 2 facts about secp256k1

The secp256k1 development takes three facts about the SEC 2 constants as hypotheses: the field
prime `p` is prime (`hp`), every point is killed by `n` (`hord : PointOrderDividesN hp`), and the
group order `n` is prime (`hn`). This module proves all three by restating EthLib's proofs
(`ethereum/EthLib`, pinned in `lakefile.toml`; see `docs/maintenance/ethlib-pin.md`).

* **Primality.** EthLib proves `Nat.Prime` for its moduli `Fp.modulus` and `Fn.modulus` with Pratt
  certificates that the kernel checks. They are the numerals `Secp256k1.p` and `Secp256k1.n`, so
  `Secp256k1.p_prime` and `Secp256k1.n_prime` are EthLib's theorems.
* **Point count.** EthLib's `card_point` counts the points of `y² = x³ + 7` over `ZMod p`, as
  Mathlib's `WeierstrassCurve.Affine`. That curve is `secp256k1Curve`, so
  `secp256k1_natCard_points` is EthLib's theorem. Every point is then killed by `n`
  (`secp256k1_pointOrderDividesN`), so `G` has order `n` (`addOrderOf_generator`), and
  `toXY_nsmul` carries `n • G = 0` to the coordinate arithmetic (`mulC_n_generator`).

`Axioms.lean` guards the axioms of every statement here.

## Main statements

* `PqStealth.Erc8441.Secp256k1.p_prime`: the secp256k1 field modulus `p = 2²⁵⁶ − 2³² − 977` is
  prime.
* `PqStealth.Erc8441.Secp256k1.n_prime`: the secp256k1 group order `n` is prime.
* `PqStealth.Erc8441.secp256k1_natCard_points`: secp256k1 has exactly `n` points (cofactor 1).
* `PqStealth.Erc8441.secp256k1_pointOrderDividesN`: the SEC 2 order fact: every point is killed
  by `n`.
* `PqStealth.Erc8441.generator_nsmul_n`: `n • G = 0`.
* `PqStealth.Erc8441.addOrderOf_generator`: the generator has order `n`.
* `PqStealth.Erc8441.mulC_n_generator`: `n · G` is the identity on coordinates.

## References

* [SEC2]: the secp256k1 constants `p` and `n` and the generator `G`.
-/

namespace PqStealth.Erc8441

/-! ## Primality of `p` and `n` -/

/-- The secp256k1 field modulus `p = 2²⁵⁶ − 2³² − 977` is prime: EthLib's Pratt certificate
`EthLib.Cryptography.Secp256k1.Fp.modulus_prime`. -/
theorem Secp256k1.p_prime : Nat.Prime Secp256k1.p :=
  EthLib.Cryptography.Secp256k1.Fp.modulus_prime

/-- The secp256k1 group order `n` is prime: EthLib's Pratt certificate
`EthLib.Cryptography.Secp256k1.Fn.modulus_prime`. -/
theorem Secp256k1.n_prime : Nat.Prime Secp256k1.n :=
  EthLib.Cryptography.Secp256k1.Fn.modulus_prime

/-! ## The point count and its consequences -/

/-- **secp256k1 has exactly `n` points** (cofactor 1): EthLib's
`EthLib.Cryptography.Secp256k1.card_point`, whose curve is `secp256k1Curve`. -/
theorem secp256k1_natCard_points : Nat.card Secp256k1Point = Secp256k1.n :=
  EthLib.Cryptography.Secp256k1.card_point

/-- **The SEC 2 order fact.** Every point is killed by `n`. This discharges the `hord` hypothesis
of the secp256k1 development. -/
theorem secp256k1_pointOrderDividesN : PointOrderDividesN Secp256k1.p_prime := by
  let _ := pointGroup Secp256k1.p_prime
  intro P
  rw [← secp256k1_natCard_points]
  exact card_nsmul_eq_zero'

/-- **`n` kills the generator.** -/
theorem generator_nsmul_n :
    letI := pointGroup Secp256k1.p_prime
    Secp256k1.n • generator = 0 :=
  secp256k1_pointOrderDividesN generator

/-- **The generator has order `n`.** -/
theorem addOrderOf_generator :
    letI := pointGroup Secp256k1.p_prime
    addOrderOf generator = Secp256k1.n := by
  let _ := pointGroup Secp256k1.p_prime
  have : Fact (Nat.Prime Secp256k1.n) := ⟨Secp256k1.n_prime⟩
  exact addOrderOf_eq_prime generator_nsmul_n generator_ne_zero

/-- `n · G` is the identity on coordinates: `toXY_nsmul` carries `generator_nsmul_n` to `mulC`. -/
theorem mulC_n_generator : mulC Secp256k1.n (toXY generator) = none := by
  let _ := pointGroup Secp256k1.p_prime
  rw [← toXY_nsmul Secp256k1.p_prime Secp256k1.n (by decide) generator, generator_nsmul_n]
  rfl

end PqStealth.Erc8441
