import PqStealth.Erc8441.Scheme3Secp256k1Concrete
import PqStealth.Erc8441.Secp256k1Sec2

/-!
# The ERC-8441 scheme-3 capstone with the SEC 2 facts discharged

`erc8441_scheme3_mlkem1024_unlinkAdvantage_le` and its inhabitance witness take the three SEC 2
facts as hypotheses: `hp : Nat.Prime p`, `hord : PointOrderDividesN hp` and
`hn : Nat.Prime n`. `Secp256k1Sec2` proves all three (`Secp256k1.p_prime`,
`secp256k1_pointOrderDividesN`, `Secp256k1.n_prime`). This module restates both theorems with
those proofs plugged in, so the SEC 2 facts are not premises.

Every other binder is kept: honest spending keys, the two ML-KEM idealization hypotheses, the
retry bound `hbad`, and the residual terms on the right (shared-secret hiding, blinding, the
ML-KEM-1024 SPR bound and `2 * pBad`). Nothing here makes a residual small. The parameterised
theorems stay; they are the general statements.

## Main statements

* `PqStealth.Erc8441.erc8441_scheme3_mlkem1024_unlinkAdvantage_le_sec2`:
  `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` at `Secp256k1.p_prime`,
  `secp256k1_pointOrderDividesN` and `Secp256k1.n_prime`
* `PqStealth.Erc8441.erc8441_scheme3_mlkem1024_hypotheses_inhabited_sec2`: the remaining
  hypotheses of `erc8441_scheme3_mlkem1024_unlinkAdvantage_le_sec2` are jointly satisfiable

## References

* [SEC2]: the secp256k1 parameters `p` and `n` whose facts `Secp256k1Sec2` proves
-/

namespace PqStealth.Erc8441

open MLKEM MLKEM.Concrete

/-- **The active scheme-3 bound at the ERC-8441 byte functions, SEC 2 facts proved.**
`erc8441_scheme3_mlkem1024_unlinkAdvantage_le` at `Secp256k1.p_prime`,
`secp256k1_pointOrderDividesN` and `Secp256k1.n_prime`; the residual terms and the remaining
hypotheses are unchanged. -/
theorem erc8441_scheme3_mlkem1024_unlinkAdvantage_le_sec2
    (spendingPubGen : ProbComp Secp256k1Point)
    (hspend : HonestSpendingKeys Secp256k1.p_prime secp256k1_pointOrderDividesN spendingPubGen)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (adv : Erc8441UnlinkAdv1024)
    (epsilonPrim epsilonKeyIdeal : ℝ) (fuel : Nat) (pBad : ℝ) (hp0 : 0 ≤ pBad)
    (hPrim : ∀ b, primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (erc8441ReducedAdv Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
        spendingPubGen adv) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (erc8441ReducedAdv Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
        spendingPubGen adv)
      PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal)
    (hbad : ∀ q ∈ pkSupport (erc8441Hybrid1024 Secp256k1.p_prime secp256k1_pointOrderDividesN
      Secp256k1.n_prime spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret),
      rejectProb (erc8441Hybrid1024 Secp256k1.p_prime secp256k1_pointOrderDividesN
        Secp256k1.n_prime spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret) (offsetValid vecToByteArray) q ≤ ENNReal.ofReal pBad) :
    (StealthScheme.scheme3
      ((erc8441Hybrid1024 Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
        spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret).withRetry (offsetValid vecToByteArray) fuel)
      erc8441ViewTag (erc8441StealthAddress Secp256k1.p_prime
        secp256k1_pointOrderDividesN)).unlinkAdvantage adv ≤
      sharedSecretHiding
        (erc8441Hybrid1024 Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
          spendingPubGen viewingPublicOfSecret
          encapsulationPublicOfSecret)
        (scheme3Aux erc8441ViewTag (erc8441StealthAddress Secp256k1.p_prime
          secp256k1_pointOrderDividesN)) adv true
      + (blindingAdvantage
          (erc8441Hybrid1024 Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
            spendingPubGen viewingPublicOfSecret
            encapsulationPublicOfSecret)
          (secp256k1BlindedAux Secp256k1.p_prime secp256k1_pointOrderDividesN ethAddress)
            erc8441ViewTag (offsetTotal vecToByteArray)
          adv true
        + blindingAdvantage
          (erc8441Hybrid1024 Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
            spendingPubGen viewingPublicOfSecret
            encapsulationPublicOfSecret)
          (secp256k1BlindedAux Secp256k1.p_prime secp256k1_pointOrderDividesN ethAddress)
            erc8441ViewTag (offsetTotal vecToByteArray)
          adv false)
      + (KEM.mlkem1024SprBound (erc8441ReducedAdv Secp256k1.p_prime secp256k1_pointOrderDividesN
        Secp256k1.n_prime spendingPubGen adv) true
          epsilonPrim epsilonKeyIdeal
        + KEM.mlkem1024SprBound (erc8441ReducedAdv Secp256k1.p_prime secp256k1_pointOrderDividesN
          Secp256k1.n_prime spendingPubGen adv) false
          epsilonPrim epsilonKeyIdeal)
      + sharedSecretHiding
        (erc8441Hybrid1024 Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
          spendingPubGen viewingPublicOfSecret
          encapsulationPublicOfSecret)
        (scheme3Aux erc8441ViewTag (erc8441StealthAddress Secp256k1.p_prime
          secp256k1_pointOrderDividesN)) adv false + 2 * pBad  :=
  erc8441_scheme3_mlkem1024_unlinkAdvantage_le Secp256k1.p_prime secp256k1_pointOrderDividesN
    Secp256k1.n_prime
    spendingPubGen hspend viewingPublicOfSecret encapsulationPublicOfSecret adv
    epsilonPrim epsilonKeyIdeal fuel pBad hp0 hPrim hKeyIdeal hbad

/-- **The remaining hypotheses of `erc8441_scheme3_mlkem1024_unlinkAdvantage_le_sec2` are jointly
satisfiable**, at the honest spending-key generator;
  `erc8441_scheme3_mlkem1024_hypotheses_inhabited`
with the SEC 2 facts proved. Non-vacuity holds outright, not modulo `hp`, `hord`, `hn`. It
does not make any residual small. -/
theorem erc8441_scheme3_mlkem1024_hypotheses_inhabited_sec2
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (adv : Erc8441UnlinkAdv1024) :
    HonestSpendingKeys Secp256k1.p_prime secp256k1_pointOrderDividesN (spendingPubOfScalar
      Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime) ∧
    ∃ epsilonPrim epsilonKeyIdeal pBad : ℝ, 0 ≤ pBad ∧
      (∀ b, primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (erc8441ReducedAdv Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
          (spendingPubOfScalar Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime)
            adv) b ≤ epsilonPrim) ∧
      (∀ b, keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (erc8441ReducedAdv Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
          (spendingPubOfScalar Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime)
            adv)
        PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal) ∧
      (∀ q ∈ pkSupport (erc8441Hybrid1024 Secp256k1.p_prime secp256k1_pointOrderDividesN
        Secp256k1.n_prime (spendingPubOfScalar Secp256k1.p_prime secp256k1_pointOrderDividesN
          Secp256k1.n_prime)
          viewingPublicOfSecret encapsulationPublicOfSecret),
        rejectProb (erc8441Hybrid1024 Secp256k1.p_prime secp256k1_pointOrderDividesN
          Secp256k1.n_prime (spendingPubOfScalar Secp256k1.p_prime secp256k1_pointOrderDividesN
            Secp256k1.n_prime)
          viewingPublicOfSecret encapsulationPublicOfSecret) (offsetValid vecToByteArray) q
          ≤ ENNReal.ofReal pBad)  :=
  erc8441_scheme3_mlkem1024_hypotheses_inhabited Secp256k1.p_prime secp256k1_pointOrderDividesN
    Secp256k1.n_prime
    viewingPublicOfSecret encapsulationPublicOfSecret adv

end PqStealth.Erc8441
