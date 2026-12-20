import PqStealth.CombinerCollision
import PqStealth.Scheme3

open OracleComp OracleSpec ENNReal

namespace PqStealth
namespace KEM

variable {D K : Type}

/-- A query-bounded, adaptive collision-freeness condition for a lazy random oracle.
The two output points are queried after the adversary stops, hence the `q + 2` bound. -/
def StrongROCollisionFree (D K : Type) [DecidableEq D] [SampleableType K]
    [DecidableEq K] (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : CollisionAdversary D K) (q : ℕ), IsTotalQueryBound A q →
    Pr{let b ← CollisionGame A}[b = true] ≤ bound q

/-- The generic lazy random oracle satisfies adaptive strong collision-freeness. -/
theorem strongROCollisionFree [DecidableEq D] [SampleableType K] [DecidableEq K]
    [Fintype K] :
    StrongROCollisionFree D K
      (fun q => ((q + 2 : ℕ) : ℝ≥0∞) ^ 2 / (2 * (Fintype.card K : ℝ≥0∞))) := by
  intro A q hq
  exact collisionGame_le A q hq

/-- Scheme 3's combiner-domain collision condition covers the viewing public key,
encapsulation key, both ciphertext components, and both component secrets. It does
not include the spending public key, view tag, or stealth address. -/
abbrev Scheme3ROCollisionFree
    (ViewingPub EncapsulationKey EphemeralPub KemCiphertext EcdhSecret KemSecret HybridSecret : Type)
    [DecidableEq ViewingPub] [DecidableEq EncapsulationKey] [DecidableEq EphemeralPub]
    [DecidableEq KemCiphertext] [DecidableEq EcdhSecret] [DecidableEq KemSecret]
    [SampleableType HybridSecret] [DecidableEq HybridSecret]
    (bound : ℕ → ℝ≥0∞) : Prop :=
  StrongROCollisionFree
    (ViewingPub × EncapsulationKey × EphemeralPub × KemCiphertext × EcdhSecret × KemSecret)
    HybridSecret bound

/-- The lazy combiner of `parallelRO`, and thus the six-input oracle underlying
`scheme3HybridKEMROWith`, meets the Scheme-3-domain collision condition. -/
theorem scheme3ROCollisionFree
    {ViewingPub EncapsulationKey EphemeralPub KemCiphertext EcdhSecret KemSecret HybridSecret : Type}
    [DecidableEq ViewingPub] [DecidableEq EncapsulationKey] [DecidableEq EphemeralPub]
    [DecidableEq KemCiphertext] [DecidableEq EcdhSecret] [DecidableEq KemSecret]
    [SampleableType HybridSecret] [DecidableEq HybridSecret] [Fintype HybridSecret] :
    Scheme3ROCollisionFree ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret
      (fun q => ((q + 2 : ℕ) : ℝ≥0∞) ^ 2 /
        (2 * (Fintype.card HybridSecret : ℝ≥0∞))) :=
  strongROCollisionFree

end KEM
end PqStealth
