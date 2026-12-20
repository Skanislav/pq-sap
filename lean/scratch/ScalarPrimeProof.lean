import PqStealth.Erc8441Concrete
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum

/-!
# Secp256k1 scalar primality scratch

`norm_num` proves primality via `Nat.minFac`, which trial-divides to the square root and is
not practical for a 256-bit input. `Nat.lucas_primality` instead accepts a certificate of
full multiplicative order modulo `n`, requiring certified prime factors of `n - 1`.
-/

namespace PqStealth.Erc8441

/-- The scalar modulus is odd and larger than one. -/
theorem scalar_modulus_gt_one : 1 < Secp256k1.n := by
  unfold Secp256k1.n
  norm_num

/-- The scalar modulus is prime once a Lucas certificate is supplied. -/
theorem scalar_prime_of_lucas_certificate (a : ZMod Secp256k1.n)
    (ha : a ^ (Secp256k1.n - 1) = 1)
    (hd : ∀ q : Nat, q.Prime → q ∣ Secp256k1.n - 1 →
      a ^ ((Secp256k1.n - 1) / q) ≠ 1) : Nat.Prime Secp256k1.n := by
  exact lucas_primality Secp256k1.n a ha hd

end PqStealth.Erc8441
