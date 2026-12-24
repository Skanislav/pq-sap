import PqStealth.Erc8441.OffsetRetry
import PqStealth.Erc8441.Secp256k1Codec
import PqStealth.Hybrid.HybridKEM.Parallel
import PqStealth.Hybrid.HybridKEM.SumBound
import PqStealth.KEM.KEMAnonymity.StealthScheme
import PqStealth.MLKEM.SPRTwoHop.Assumptions
import PqStealth.MLKEM.SPRTwoHop.Decomposition

/-!
# Concrete secp256k1 instantiation of the scheme-3 combiner packers

`HybridCombineLink`'s active 1024 witness packs points as abstract 33-byte vectors. Here the
points are Mathlib secp256k1 points and the packers are the real encodings: SEC1 compressed
points (`compressPoint`) for `viewing_pk_ec` and `epk`, and the 32-byte big-endian `x`
coordinate (`xCoordBytes`) as the ECDH shared secret `ss_ec` (ERC-8441 §1.2 note 1). The ML-KEM
packers are the size-correct 1024 packers.

`xCoordBytes` maps the identity to 32 zero bytes. Honest ECDH (a nonzero scalar times a nonzero
point in the prime-order group) does not produce the identity, so the ERC never encodes it; that
fact is not used or proved here. `xCoordBytes` is not injective (`P` and `-P` share `x`), and
does not need to be: packer injectivity is required of the ECDH secret after `f` has been
applied, where the packer is `id`.

The second part fixes every ERC-8441 byte function in the #89 retry capstone: the domain
separator, these packers, `f := xCoordBytes`, the view tag `viewTag` of the shared secret's bytes,
`addrOf := ethAddress`, and the offset of the shared secret's bytes (`offsetTotal`, with the
retry bridging the ERC's partial offset). What remains is the residual list of that capstone:
the SEC 2 hypotheses, honest spending keys, the two shared-secret-hiding terms, the two
`blindingAdvantage` terms, the two ML-KEM idealization hypotheses, and `pBad`. No byte-to-game
equivalence is claimed: the game still samples ML-KEM values from the model, and the packers
are injective only on size-correct ML-KEM data.

## Main definitions

* `PqStealth.Erc8441.xCoordBytes`: the ECDH shared secret `ss_ec`: the 32-byte big-endian `x`
  coordinate.
* `PqStealth.Erc8441.erc8441StealthAddress`: the ERC-8441 stealth address (§2.4):
  `ethAddress (P + offset(ss) · G)`, with the offset made total.
* `PqStealth.Erc8441.erc8441ViewTag`: the ERC-8441 view tag of a shared secret (§1.3).

## Main statements

* `PqStealth.Erc8441.erc8441_scheme3_mlkem1024_unlinkAdvantage_le`: the active scheme-3 bound at
  the ERC-8441 byte functions; no residual term is estimated.
* `PqStealth.Erc8441.secp256k1Packers1024_injOn`: the concrete packers are injective on every
  point (under `Nat.Prime p`) and on size-correct ML-KEM-1024 keys and ciphertexts.
* `PqStealth.Erc8441.erc8441_scheme3_mlkem1024_hypotheses_inhabited`: given the SEC 2 facts, the
  remaining hypotheses of the bound are jointly satisfiable.

## References

* [SEC1]: the compressed point encoding of `viewing_pk_ec` and `epk`.
* [SEC2]: the secp256k1 facts `hp`, `hord` and `hn`, taken as hypotheses.
-/

open OracleComp

namespace PqStealth.Erc8441

/-- The ECDH shared secret `ss_ec`: the 32-byte big-endian `x` coordinate. The identity maps to
32 zero bytes. -/
def xCoordBytes : Secp256k1Point → Vector UInt8 32
  | .zero => Vector.replicate 32 0
  | .some x _ _ => ⟨(fpBytes x).data, fpBytes_size x⟩

/-- The ERC-8441 packers over secp256k1 and ML-KEM-1024: compressed points for the viewing and
ephemeral keys, the size-correct ML-KEM-1024 packers, and `ss_ec` as already-packed bytes. -/
def secp256k1Packers1024 : CombinerPackers Secp256k1Point
    (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
    Secp256k1Point (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
    (Vector UInt8 32) 1568 1568 :=
  ⟨compressPoint, mlkem1024EkPacker, compressPoint, mlkem1024CtPacker, id⟩

/-- The concrete packers are injective where the protocol needs them: on every point (under
`Nat.Prime p`) and on size-correct ML-KEM-1024 keys and ciphertexts. -/
theorem secp256k1Packers1024_injOn (hp : Nat.Prime Secp256k1.p) :
    secp256k1Packers1024.InjOn mlkem1024WellFormedEk mlkem1024WellFormedCt :=
  ⟨compressPoint_injective hp, mlkem1024EkPacker_injOn, compressPoint_injective hp,
    mlkem1024CtPacker_injOn, Function.injective_id⟩

/-! ## The ERC-8441 byte functions in the retry capstone -/

open MLKEM MLKEM.Concrete

/-- The ERC-8441 domain separator as bytes. -/
abbrev erc8441Ds : ByteArray := asciiBytes domainSeparator

/-- The ERC-8441 view tag of a shared secret (§1.3). -/
def erc8441ViewTag (k : MLKEM.SharedSecret) : ByteArray := viewTag (vecToByteArray k)

/-- The ERC-8441 stealth address (§2.4): `ethAddress (P + offset(ss) · G)`, with the offset made
total (`offsetTotal`); the retry KEM makes the invalid-offset branch unobservable up to `pBad`. -/
noncomputable abbrev erc8441StealthAddress (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) : Secp256k1Point → MLKEM.SharedSecret → ByteArray :=
  secp256k1StealthAddress hp hord ethAddress (offsetTotal vecToByteArray)

/-- The scheme-3 adversary at the ERC-8441 types. -/
abbrev Erc8441UnlinkAdv1024 : Type :=
  StealthScheme.UnlinkAdv
    (Scheme3MetaAddress Secp256k1Point Secp256k1Point
      (EncapsulationKey mlkem1024 mlkem1024Encoding))
    (Scheme3Announcement Secp256k1Point (Ciphertext mlkem1024 mlkem1024Encoding)
      ByteArray ByteArray)

/-- The scheme-3 hybrid KEM with every ERC-8441 byte function fixed. -/
noncomputable abbrev erc8441Hybrid1024 (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n) (spendingPubGen : ProbComp Secp256k1Point)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding) :=
  scheme3HybridKEM spendingPubGen
    (KEM.parallel (secp256k1KEM hp hord hn xCoordBytes) PqStealth.mlkem1024KEM
      viewingPublicOfSecret encapsulationPublicOfSecret
      (concreteCombine secp256k1Packers1024 erc8441Ds))

/-- The ML-KEM reduction adversary of the capstone, at the ERC-8441 byte functions. -/
noncomputable abbrev erc8441ReducedAdv (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n) (spendingPubGen : ProbComp Secp256k1Point)
    (adv : Erc8441UnlinkAdv1024) :=
  KEM.redAdv₂ (secp256k1KEM hp hord hn xCoordBytes)
    (scheme3AdvReduce spendingPubGen
      (adv.cipherOf (scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord))))

/-- **The active scheme-3 bound at the ERC-8441 byte functions.** The #89 retry capstone with
the domain separator, packers, ECDH secret encoding, view tag, address and offset all fixed to
the ERC's. The residual terms and hypotheses are unchanged; none is estimated. -/
theorem erc8441_scheme3_mlkem1024_unlinkAdvantage_le
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (spendingPubGen : ProbComp Secp256k1Point)
    (hspend : HonestSpendingKeys hp hord spendingPubGen)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (adv : Erc8441UnlinkAdv1024)
    (epsilonPrim epsilonKeyIdeal : ℝ) (fuel : Nat) (pBad : ℝ) (hp0 : 0 ≤ pBad)
    (hPrim : ∀ b, primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (erc8441ReducedAdv hp hord hn spendingPubGen adv) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (erc8441ReducedAdv hp hord hn spendingPubGen adv)
      PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal)
    (hbad : ∀ q ∈ pkSupport (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret),
      rejectProb (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret) (offsetValid vecToByteArray) q ≤ ENNReal.ofReal pBad) :
    (StealthScheme.scheme3
      ((erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret).withRetry (offsetValid vecToByteArray) fuel)
      erc8441ViewTag (erc8441StealthAddress hp hord)).unlinkAdvantage adv ≤
      sharedSecretHiding
        (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
          encapsulationPublicOfSecret)
        (scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord)) adv true
      + (blindingAdvantage
          (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
            encapsulationPublicOfSecret)
          (secp256k1BlindedAux hp hord ethAddress) erc8441ViewTag (offsetTotal vecToByteArray)
          adv true
        + blindingAdvantage
          (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
            encapsulationPublicOfSecret)
          (secp256k1BlindedAux hp hord ethAddress) erc8441ViewTag (offsetTotal vecToByteArray)
          adv false)
      + (KEM.mlkem1024SprBound (erc8441ReducedAdv hp hord hn spendingPubGen adv) true
          epsilonPrim epsilonKeyIdeal
        + KEM.mlkem1024SprBound (erc8441ReducedAdv hp hord hn spendingPubGen adv) false
          epsilonPrim epsilonKeyIdeal)
      + sharedSecretHiding
        (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
          encapsulationPublicOfSecret)
        (scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord)) adv false + 2 * pBad :=
  secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_retry hp hord hn xCoordBytes
    secp256k1Packers1024 erc8441Ds spendingPubGen hspend viewingPublicOfSecret
    encapsulationPublicOfSecret erc8441ViewTag ethAddress adv
    epsilonPrim epsilonKeyIdeal fuel pBad hp0 hPrim hKeyIdeal hbad

/-- **Given the SEC 2 facts, the remaining hypotheses of
`erc8441_scheme3_mlkem1024_unlinkAdvantage_le` are jointly satisfiable**, at the honest
spending-key generator: `hspend` by `honestSpendingKeys_spendingPubOfScalar`, the idealization
bounds by the maximum of each residual's two branches, and `hbad` at `pBad = 1`. `hp`, `hord`
and `hn` are inputs here: `Secp256k1Sec2` proves them, and `Erc8441Sec2Closed` restates this
theorem with them discharged. It does not make any residual small. -/
theorem erc8441_scheme3_mlkem1024_hypotheses_inhabited
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (adv : Erc8441UnlinkAdv1024) :
    HonestSpendingKeys hp hord (spendingPubOfScalar hp hord hn) ∧
    ∃ epsilonPrim epsilonKeyIdeal pBad : ℝ, 0 ≤ pBad ∧
      (∀ b, primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (erc8441ReducedAdv hp hord hn (spendingPubOfScalar hp hord hn) adv) b ≤ epsilonPrim) ∧
      (∀ b, keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (erc8441ReducedAdv hp hord hn (spendingPubOfScalar hp hord hn) adv)
        PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal) ∧
      (∀ q ∈ pkSupport (erc8441Hybrid1024 hp hord hn (spendingPubOfScalar hp hord hn)
          viewingPublicOfSecret encapsulationPublicOfSecret),
        rejectProb (erc8441Hybrid1024 hp hord hn (spendingPubOfScalar hp hord hn)
          viewingPublicOfSecret encapsulationPublicOfSecret) (offsetValid vecToByteArray) q
          ≤ ENNReal.ofReal pBad) := by
  refine ⟨honestSpendingKeys_spendingPubOfScalar hp hord hn,
    max (primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (erc8441ReducedAdv hp hord hn (spendingPubOfScalar hp hord hn) adv) false)
      (primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (erc8441ReducedAdv hp hord hn (spendingPubOfScalar hp hord hn) adv) true),
    max (keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (erc8441ReducedAdv hp hord hn (spendingPubOfScalar hp hord hn) adv)
        PqStealth.mlkem1024CompressedUniformCiphertext false)
      (keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (erc8441ReducedAdv hp hord hn (spendingPubOfScalar hp hord hn) adv)
        PqStealth.mlkem1024CompressedUniformCiphertext true),
    1, zero_le_one, ?_, ?_, ?_⟩
  · intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro q _
    rw [ENNReal.ofReal_one]
    exact prEvent_le_one _

end PqStealth.Erc8441
