import PqStealth.Erc8441EnvelopeReplay

/-! Seed-based ERC-8441 keygen validation and the published V3-09 seed outputs. -/
namespace PqStealth.Erc8441.VectorReplay

open PqStealth.Erc8441

/-- The two EC seed components must be valid, distinct scalars, and the spending
seed must not be copied into either half of the delegated ML-KEM seed. -/
def deriveSeedParts (seed : ByteArray) : Option (Scalar × Scalar × ByteArray × ByteArray) := do
  let (spending, viewing, d, z) ← parseSeed seed
  let spendingScalar ← validateBase spending
  let viewingScalar ← validateBase viewing
  if spending = viewing || spending = d || spending = z then none
  else some (spendingScalar, viewingScalar, d, z)

/-- A seed assembled from four explicitly supplied 32-byte components. -/
def seedFromParts (spending viewing d z : ByteArray) : ByteArray :=
  spending ++ viewing ++ d ++ z

/-- All three V3-02 copied-component seeds are rejected, whereas V3-02a is not. -/
theorem v302_rejects_each_copied_component :
    let spending := hexBA "1111111111111111111111111111111111111111111111111111111111111111"
    let other := hexBA "4444444444444444444444444444444444444444444444444444444444444444"
    deriveSeedParts (seedFromParts spending spending other other) = none ∧
    deriveSeedParts (seedFromParts spending other spending other) = none ∧
    deriveSeedParts (seedFromParts spending other other spending) = none := by
  native_decide

/-- V3-01's shortened seeds cannot reach derivation. -/
theorem v301_short_seed_rejected :
    deriveSeedParts (seedV301.extract 0 96) = none ∧
    deriveSeedParts (seedV301.extract 0 127) = none := by
  native_decide

/-- The published V3-09 seed derives the master spending scalar, viewing
scalar, and the exact 96-byte delegated tracking material. -/
theorem v309_seed_derives_master_and_tracking :
    (deriveSeedParts seedV301).map (fun p =>
      (bytesBE p.1.val 32, bytesBE p.2.1.val 32,
        bytesBE p.2.1.val 32 ++ p.2.2.1 ++ p.2.2.2)) =
      some (hexBA "1111111111111111111111111111111111111111111111111111111111111111",
            hexBA "3333333333333333333333333333333333333333333333333333333333333333",
            hexBA "3333333333333333333333333333333333333333333333333333333333333333e582b7d75e6c80b05ae392a1fc9f7153b12390fd99930368cc67a768baebc8a01cdacb8740c0b87c4a379575f187b367cbfa3b300bf591b109f79816e9cbe8f0") := by
  native_decide

/-- The V3-02a fixture accepts a distinct spending seed despite its other three equal components;
this checks seed validation, not the runner's separate key-generation output check. -/
theorem v302a_distinct_seed_accepted :
    (deriveSeedParts (hexBA "1111111111111111111111111111111111111111111111111111111111111111" ++
      hexBA "4444444444444444444444444444444444444444444444444444444444444444" ++
      hexBA "4444444444444444444444444444444444444444444444444444444444444444" ++
      hexBA "4444444444444444444444444444444444444444444444444444444444444444")).isSome = true := by
  native_decide

end PqStealth.Erc8441.VectorReplay
