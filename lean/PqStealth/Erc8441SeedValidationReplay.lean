import PqStealth.Erc8441EnvelopeReplay

/-!
# ERC-8441 seed validation replay

This module models only the pre-KEM validation boundary: the fixed-width seed is split,
spending is compared with each delegated component, and both EC scalars are range checked
without reduction. Acceptance means these checks passed, not that key generation succeeded.
It neither executes KEM keygen nor computes the V3-09 ACVP ML-KEM keygen output, and it
does not prove the behavior of the Python implementation. The executable replay checks use
`native_decide` and are not kernel-only security proofs.
-/

namespace PqStealth.Erc8441.VectorReplay

open PqStealth.Erc8441

/-- Parse and validate the inputs available immediately before KEM key generation. -/
def validateSeed (seed : ByteArray) : Option (Scalar × Scalar × ByteArray × ByteArray) := do
  let (spending, viewing, d, z) ← parseSeed seed
  if spending == viewing || spending == d || spending == z then none else
  let spendingScalar ← validateBase spending
  let viewingScalar ← validateBase viewing
  some (spendingScalar, viewingScalar, d, z)

private def repeated (b : UInt8) : ByteArray := ByteArray.mk (Array.replicate 32 b)

private def seed (spending viewing d z : ByteArray) : ByteArray :=
  spending ++ viewing ++ d ++ z

-- The runner obtains its d and z inputs from the seed already recorded by the envelope replay.
private def runnerD : ByteArray := seedV301.extract 64 96
private def runnerZ : ByteArray := seedV301.extract 96 128

/-- V3-02 rejects spending copied into each delegated field, for fixture and runner inputs. -/
theorem v302_duplicate_components_rejected :
    let sp := repeated 0x11
    let fill := repeated 0x44
    validateSeed (seed sp sp fill fill) = none ∧
    validateSeed (seed sp fill sp fill) = none ∧
    validateSeed (seed sp fill fill sp) = none ∧
    validateSeed (seed sp sp fill runnerZ) = none ∧
    validateSeed (seed sp fill sp runnerZ) = none := by
  native_decide

/-- V3-02a's fixture and runner inputs pass pre-KEM validation; delegated fields may coincide. -/
theorem v302a_positive_controls :
    let sp := repeated 0x11
    let fill := repeated 0x44
    (validateSeed (seed sp fill fill fill)).isSome = true ∧
    (validateSeed (seed sp fill runnerD runnerZ)).isSome = true := by
  native_decide

/-- The pre-KEM validator rejects truncated and overlong seed envelopes. -/
theorem seed_validation_length_controls :
    validateSeed (seedV301.extract 0 127) = none ∧
    validateSeed (seedV301.push 0) = none := by
  native_decide

/-- V3-10 rejects zero and the order in either scalar position and accepts order minus one. -/
theorem v310_scalar_boundaries :
    let zero := bytesBE 0 32
    let order := bytesBE Secp256k1.n 32
    let below := bytesBE (Secp256k1.n - 1) 32
    let other := repeated 0x33
    validateSeed (seed zero other runnerD runnerZ) = none ∧
    validateSeed (seed order other runnerD runnerZ) = none ∧
    (validateSeed (seed below other runnerD runnerZ)).map (fun p => p.1.val) =
      some (Secp256k1.n - 1) ∧
    validateSeed (seed other zero runnerD runnerZ) = none ∧
    validateSeed (seed (repeated 0x11) zero runnerD runnerZ) = none ∧
    validateSeed (seed other order runnerD runnerZ) = none ∧
    (validateSeed (seed other below runnerD runnerZ)).map (fun p => p.2.1.val) =
      some (Secp256k1.n - 1) := by
  native_decide

end PqStealth.Erc8441.VectorReplay
