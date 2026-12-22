import PqStealth.KEM.KEMAnonymity.Oracle

/-!
# The unintended-key guessing game

The CCA analysis of a parallel hybrid (`docs/active-security/cca-hybrid-anonymity.md`) has one term that IND-CCA
of a leg does not bound. A decapsulation query `(1-b, (c₁′, c₂*))` is legal for the hybrid
adversary, and its answer is the combiner applied to leg 2's decapsulation of the challenge
ciphertext `c₂*` under the *unintended* secret key. For an implicit-rejection KEM such as ML-KEM
that value is the rejection output `J(z, c₂*)` of the other key's secret `z`. The adversary wins a
combiner-query bad event exactly when it names that value.

This module defines the game that isolates the value, with a *named* adversary and a bounded
guess list, so the hybrid bound can cite `UKG_Advantage kem runtime q (reduction adv)` instead of
a hypothesis over all adversaries (which holds only at a trivial `ε`).

* `UKG_Adversary`: like an ANO-CCA adversary, with both decapsulation oracles, but its final move
  is a list of guesses for the unintended key's decapsulation of the challenge ciphertext.
* `UKG_Game`: the hidden bit picks the key that encapsulates; the adversary wins if its list has
  at most `q` entries and contains the *other* key's decapsulation of the challenge ciphertext.
* `UKG_Advantage`: the winning probability.

This module defines the game only. The ML-KEM-768 bound is `UKG_Advantage_le_jpred` in
`PqStealth/MLKEM/UnintendedKeyMLKEM.lean`.
-/

open MeasureTheory OracleComp

namespace PqStealth

namespace KEM

/-- Adversary for the unintended-key game. It has the ANO-CCA oracle interface (a decapsulation
oracle for both keys, masking the challenge ciphertext after the challenge) and ends by
outputting a list of candidate values. -/
structure UKG_Adversary {ι : Type} (spec : OracleSpec ι) (PK C K : Type) where
  /-- Internal adversary state carried across the challenge. -/
  State : Type
  /-- Pre-challenge phase: sees both public keys, may decapsulate under both. -/
  pre : PK → PK → OracleComp (anonOracleSpec spec C K) State
  /-- Post-challenge phase: sees the challenge ciphertext, oracle still live (the challenge
  ciphertext is masked), and outputs its guesses. -/
  guess : State → C → OracleComp (anonOracleSpec spec C K) (List K)

/-- The unintended-key game. The hidden bit picks which key encapsulates; the adversary wins if
its list has at most `q` entries and contains the *other* key's decapsulation of the challenge
ciphertext. The length cap is what keeps the game non-trivial: without it the list could be all
of `K`. -/
noncomputable def UKG_Game {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C] [DecidableEq K] (q : ℕ)
    (adv : UKG_Adversary spec PK C K) : OracleComp spec Bool := do
  let (pk0, sk0) ← kem.keygen
  let (pk1, sk1) ← kem.keygen
  let st ← simulateQ (anoPreChallengeImpl kem sk0 sk1) (adv.pre pk0 pk1)
  let b ← runtime.liftProbComp ($ᵗ Bool)
  let (cStar, _) ← kem.encaps (if b then pk1 else pk0)
  let gs ← simulateQ (anoPostChallengeImpl kem sk0 sk1 cStar) (adv.guess st cStar)
  let other ← kem.decaps (if b then sk0 else sk1) cStar
  return decide (gs.length ≤ q ∧ ∃ k ∈ gs, other = some k)

/-- The winning probability of the unintended-key game. -/
noncomputable def UKG_Advantage {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C] [DecidableEq K] (q : ℕ)
    (adv : UKG_Adversary spec PK C K) : ℝ :=
  ((runtime.evalDist (UKG_Game kem runtime q adv)) {true}).toReal

end KEM

end PqStealth
