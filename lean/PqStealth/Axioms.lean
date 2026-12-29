import PqStealth.Erc8441.AddressBlinding
import PqStealth.Erc8441.CCAHybridMLKEM1024
import PqStealth.Erc8441.Erc8441Concrete
import PqStealth.Erc8441.Erc8441Sec2Closed
import PqStealth.Erc8441.Erc8441WireVectors
import PqStealth.Erc8441.ErcModelAgreement
import PqStealth.Erc8441.ErcModelEkCheck
import PqStealth.Erc8441.ErcModelMetaAddress
import PqStealth.Erc8441.ErcModelMethods
import PqStealth.Erc8441.ErcModelScan
import PqStealth.Erc8441.ErcModelSender
import PqStealth.Erc8441.HybridCombineInj
import PqStealth.Erc8441.HybridCombineLink
import PqStealth.Erc8441.OffsetDigest
import PqStealth.Erc8441.OffsetRetry
import PqStealth.Erc8441.ScannerTiming
import PqStealth.Erc8441.Scheme3BytesGame
import PqStealth.Erc8441.Scheme3ROMDetection
import PqStealth.Erc8441.Scheme3ROMUnlink
import PqStealth.Erc8441.Erc8441Methods
import PqStealth.Erc8441.Scheme3Secp256k1Concrete
import PqStealth.Erc8441.Secp256k1Codec
import PqStealth.Erc8441.Secp256k1CodecVectors
import PqStealth.Erc8441.Secp256k1KEM
import PqStealth.Erc8441.Secp256k1KeyCollision
import PqStealth.Erc8441.Secp256k1Sec2
import PqStealth.Foundations.Blinding
import PqStealth.Foundations.Invariants
import PqStealth.Foundations.Reorder
import PqStealth.Hybrid.CCAHybridReal
import PqStealth.Hybrid.CombinerCollision
import PqStealth.Hybrid.EcdhKEM
import PqStealth.Hybrid.HybridKEM.FreeRider
import PqStealth.Hybrid.HybridKEM.FreeRiderCondition
import PqStealth.Hybrid.HybridKEM.Marginals
import PqStealth.Hybrid.HybridKEM.Parallel
import PqStealth.Hybrid.HybridKEM.SumBound
import PqStealth.Hybrid.HybridMLKEM
import PqStealth.Hybrid.HybridRO
import PqStealth.KEM.AnonymityFromSPR
import PqStealth.KEM.Games
import PqStealth.KEM.KEMAnonymity.Basic
import PqStealth.KEM.KEMAnonymity.Oracle
import PqStealth.KEM.KEMAnonymity.Runtime
import PqStealth.KEM.KEMAnonymity.SPRReduction
import PqStealth.KEM.KEMAnonymity.StealthScheme
import PqStealth.KEM.KEMProfile
import PqStealth.KEM.MatchOracle
import PqStealth.KEM.SharedSecretHiding
import PqStealth.KEM.UpstreamANO
import PqStealth.MLKEM.ClosedUnlinkability
import PqStealth.MLKEM.MLKEM
import PqStealth.MLKEM.SPRCCA
import PqStealth.MLKEM.SPRTwoHop.Assumptions
import PqStealth.MLKEM.SPRTwoHop.Decomposition
import PqStealth.MLKEM.SPRTwoHop.Hops
import PqStealth.MLKEM.SPRTwoHop.Instances
import PqStealth.MLKEM.UnintendedKeyMLKEM
import PqStealth.Scheme.ANOAssumption
import PqStealth.Scheme.DetectionSoundness
import PqStealth.Scheme.EcdhHybrid768
import PqStealth.Scheme.PaymentObservation
import PqStealth.Scheme.Scheme3
import PqStealth.Scheme.Scheme3Observation
import PqStealth.Scheme.Scheme3ToScheme5Channel
import PqStealth.Scheme.Scheme3Transport
import PqStealth.Scheme.Scheme3Wire
import PqStealth.Scheme.Scheme5
import PqStealth.Crypto.KAT

/-!
# Build-checked axiom audit

`#print axioms t` lists the axioms in `t`'s dependency cone; any `sorry` in that
cone adds `sorryAx`. Wrapping it in `#guard_msgs` turns the printed list into an
assertion, so a mismatch is a compile ERROR rather than an `info:` line someone
has to read. This module imports the whole development and the root imports it,
so `lake build` fails the moment a headline theorem gains a `sorry` or an axiom.

The expected lists are the ones actually observed, not a uniform aspiration:
the pure-algebra facts need only `propext`, and theorems such as
`PqStealth.KEM.simulateQ_toANO_CCA` need `propext` and `Quot.sound`. Freezing each theorem's own list is what makes a
newly classical proof visible. `whitespace := lax` is required because
`#print axioms` line-wraps for long names.
-/

/-! ## Algebraic core (`Blinding`) -/

/-- info: 'PqStealth.blinded_key_correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.blinded_key_correctness

/-- info: 'PqStealth.stealth_pk_eq_blinded_keypair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.stealth_pk_eq_blinded_keypair

/-- info: 'PqStealth.stealth_pk_rounding_error_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.stealth_pk_rounding_error_concrete

/-- info: 'PqStealth.stealth_pk_rounding_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.stealth_pk_rounding_error

/-! ## Signing invariants, ownership bridge, encodings (`Invariants`) -/

/-- info: 'PqStealth.cInfNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.cInfNorm_add_le

/-- info: 'PqStealth.blinded_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.blinded_norm_bound

/-- info: 'PqStealth.beta_blinded_eq_two_beta' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.beta_blinded_eq_two_beta

/-- info: 'PqStealth.ownership_iff_signing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ownership_iff_signing

/-- info: 'PqStealth.blinded_is_ownership_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.blinded_is_ownership_witness

/-- info: 'PqStealth.stealth_t1_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.stealth_t1_roundtrip

/-- info: 'PqStealth.meta_address_roundtrips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.meta_address_roundtrips

/-- info: 'PqStealth.meta_address_roundtrips_5633' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.meta_address_roundtrips_5633

/-- info: 'PqStealth.meta_address_commit_roundtrips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.meta_address_commit_roundtrips

/-- info: 'PqStealth.meta_address_commit_roundtrips_1217' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.meta_address_commit_roundtrips_1217

/-- info: 'PqStealth.metaAddress_size_mldsa65_mlkem768' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.metaAddress_size_mldsa65_mlkem768

/-- info: 'PqStealth.metaAddressCommit_size_mlkem768' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.metaAddressCommit_size_mlkem768

/-! ## Unlinkability game (`Games`) -/

/-- info: 'PqStealth.StealthScheme.unlinkAdvantage_eq_branchDistAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.unlinkAdvantage_eq_branchDistAdvantage

/-! ## KEM anonymity and the two KEM-based schemes (`KEMAnonymity`) -/

/-- info: 'PqStealth.KEM.anonAdvantage_eq_branchDistAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_eq_branchDistAdvantage

/-- info: 'PqStealth.unlinkAdvantage_ofKEM_eq_anonAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.unlinkAdvantage_ofKEM_eq_anonAdvantage

/-- info: 'PqStealth.unlinkAdvantage_ofKEMFull_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.unlinkAdvantage_ofKEMFull_le

/-! ## Parallel hybrid KEM (`HybridKEM`) -/

/-- info: 'PqStealth.KEM.parallel_perfectlyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.parallel_perfectlyCorrect

/-! ## δ-correctness and δ-completeness (`DeltaCompleteness`) -/

/-- info: 'PqStealth.KEM.deltaCorrect_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.deltaCorrect_one

/-- info: 'PqStealth.KEM.deltaCorrect_zero_of_correctOnSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.deltaCorrect_zero_of_correctOnSupport

/-- info: 'PqStealth.KEM.deltaCorrect_zero_of_perfectlyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.deltaCorrect_zero_of_perfectlyCorrect

/-- info: 'PqStealth.KEM.parallel_deltaCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.parallel_deltaCorrect

/-- info: 'PqStealth.completeWithin_ofKEMFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.completeWithin_ofKEMFull

/-! ## Shared-secret hiding as a real-or-random bias (`SharedSecretHiding`) -/

/-- info: 'PqStealth.sharedSecretHiding_eq_rorBias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.sharedSecretHiding_eq_rorBias

/-! ## Anonymity from ciphertext pseudorandomness (`AnonymityFromSPR`) -/

/-- info: 'PqStealth.KEM.anonAdvantage_le_sprAdv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_le_sprAdv

/-- info: 'PqStealth.KEM.simulateQ_toANO_CCA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.simulateQ_toANO_CCA

/-- info: 'PqStealth.KEM.ANO_CCA_Advantage_le_of_spr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ANO_CCA_Advantage_le_of_spr

/-- info: 'PqStealth.KEM.ANO_CCA_Advantage_le_of_spr_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ANO_CCA_Advantage_le_of_spr_full


/-- info: 'PqStealth.probComp_hnf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.probComp_hnf

/-- info: 'PqStealth.probComp_heval_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.probComp_heval_pure

/-- info: 'PqStealth.probComp_heval_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.probComp_heval_bind

/-- info: 'PqStealth.probComp_heval_liftProbComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.probComp_heval_liftProbComp

/-- info: 'PqStealth.mlkem768_ANO_CCA_Advantage_le_sprTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem768_ANO_CCA_Advantage_le_sprTerms

/-- info: 'PqStealth.mlkem1024_sprAdv_le_three_mlwe_compressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_sprAdv_le_three_mlwe_compressed

/-- info: 'PqStealth.KEM.anonAdvantage_parallel_mlkem1024_le_mlwe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_parallel_mlkem1024_le_mlwe

/-- info: 'PqStealth.KEM.anonAdvantage_parallel_mlkem1024_le_mlwe_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_parallel_mlkem1024_le_mlwe_inhabited

/-- info: 'PqStealth.scheme3_mlkem1024_sizes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3_mlkem1024_sizes

/-- info: 'PqStealth.mlkem1024_sprAdv_le_two_hop_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_sprAdv_le_two_hop_decomposition

/-- info: 'PqStealth.mlkem1024_decaps_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_decaps_total

/-- info: 'PqStealth.encodingRegularity_mlkem1024CompressedUniformCiphertext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.encodingRegularity_mlkem1024CompressedUniformCiphertext

/-! ## ERC-8441 ANO-CCA assumption layer (`ANOAssumption`) -/

/-- info: 'PqStealth.scheme3ParallelHybrid768' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3ParallelHybrid768

/-- info: 'PqStealth.hybrid768AnonAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.hybrid768AnonAdvantage


/-! ## ERC-8441 scheme-3 abstract model (`Scheme3`) -/

/-- info: 'PqStealth.scheme3_completeWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3_completeWithin

/-- info: 'PqStealth.scheme3_unlinkAdvantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3_unlinkAdvantage_le

/-- info: 'PqStealth.scheme3_unlinkAdvantage_le_of_anonAdvantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3_unlinkAdvantage_le_of_anonAdvantage_le

/-- info: 'PqStealth.scheme3_unlinkAdvantage_le_of_sprTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3_unlinkAdvantage_le_of_sprTerms

/-- info: 'PqStealth.scheme3HybridKEM_anonAdvantage_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3HybridKEM_anonAdvantage_lift

/-- info: 'PqStealth.scheme3HybridKEM_anonAdvantage_reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3HybridKEM_anonAdvantage_reduce

/-! ## Scheme-3 wire-format and fail-closed-scanning invariants (`Scheme3Wire`) -/

/-- info: 'PqStealth.scheme3EphemeralPubKey_roundtrips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3EphemeralPubKey_roundtrips

/-- info: 'PqStealth.scheme3EphemeralPubKeyEncode_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3EphemeralPubKeyEncode_length

/-- info: 'PqStealth.mlkem768_decaps_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem768_decaps_total

/-- info: 'PqStealth.mlkem768_scan_is_total_and_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem768_scan_is_total_and_pure

/-- info: 'PqStealth.scheme3HybridKEM_deltaCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3HybridKEM_deltaCorrect

/-- info: 'PqStealth.scheme3HybridKEMOfComponents_deltaCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3HybridKEMOfComponents_deltaCorrect

/-- info: 'PqStealth.unlinkAdvantage_ofKEMFull_le_full_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.unlinkAdvantage_ofKEMFull_le_full_decomposition

/-! ## Honest signing keys (`Invariants`) -/

/-- info: 'PqStealth.blinded_is_signing_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.blinded_is_signing_key

/-! ## Detection completeness of the KEM-based scheme (`KEMAnonymity`) -/

/-- info: 'PqStealth.perfectlyComplete_ofKEMFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.perfectlyComplete_ofKEMFull

/-! ## Hiding terms are VCVio's KEM IND-CPA advantage (`SharedSecretHiding`) -/

/-- info: 'PqStealth.sharedSecretHiding_eq_indCpaAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.sharedSecretHiding_eq_indCpaAdvantage

/-- info: 'PqStealth.unlinkAdvantage_ofKEMFull_le_indCpa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.unlinkAdvantage_ofKEMFull_le_indCpa

/-! ## ML-KEM-768 without instance hypotheses (`MLKEM`) -/

/-- info: 'PqStealth.mlkem768_unlinkAdvantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem768_unlinkAdvantage_le

/-- info: 'PqStealth.mlkem768_unlinkAdvantage_le_full_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem768_unlinkAdvantage_le_full_decomposition

/-- info: 'PqStealth.mlkem768_unlinkAdvantage_le_indCpa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem768_unlinkAdvantage_le_indCpa

/-- info: 'PqStealth.isEmpty_sampleableType_mlkem768Ciphertext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.isEmpty_sampleableType_mlkem768Ciphertext

/-! ## The two MLWE hops of SPR (`SPRTwoHop`) -/

/-- info: 'PqStealth.KEM.evalDist_anonSetup_bind_anonBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.evalDist_anonSetup_bind_anonBranch

/-- info: 'PqStealth.LearningWithErrors.advantage_eq_boolDistAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.LearningWithErrors.advantage_eq_boolDistAdvantage

/-- info: 'PqStealth.idealEncrypt_pkOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.idealEncrypt_pkOf

/-- info: 'PqStealth.game0_keyHopProblem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.game0_keyHopProblem

/-- info: 'PqStealth.game0_keyRestorationAdv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.game0_keyRestorationAdv

/-- info: 'PqStealth.game1_keyRestorationAdv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.game1_keyRestorationAdv

/-- info: 'PqStealth.keyRestoration_le_mlwe_add_keyIdealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.keyRestoration_le_mlwe_add_keyIdealization

/-- info: 'PqStealth.game1_keyHopProblem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.game1_keyHopProblem

/-- info: 'PqStealth.game0_ctHopProblem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.game0_ctHopProblem

/-- info: 'PqStealth.game1_ctHopProblem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.game1_ctHopProblem

/-- info: 'PqStealth.simulatorGap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.simulatorGap_le

/-- info: 'PqStealth.sprAdv_le_two_hop_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.sprAdv_le_two_hop_decomposition

/-- info: 'PqStealth.mlkem768_sprAdv_le_two_hop_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem768_sprAdv_le_two_hop_decomposition

/-- info: 'PqStealth.sprAdv_le_three_mlwe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.sprAdv_le_three_mlwe

/-- info: 'PqStealth.encodingRegularity_mlkem768CompressedUniformCiphertext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.encodingRegularity_mlkem768CompressedUniformCiphertext

/-- info: 'PqStealth.mlkem768_sprAdv_le_three_mlwe_compressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem768_sprAdv_le_three_mlwe_compressed

/-- info: 'PqStealth.sprAdv_le_three_mlwe_hypotheses_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.sprAdv_le_three_mlwe_hypotheses_inhabited

/-! ## Closed ML-KEM-768 unlinkability (`ClosedUnlinkability`) -/
/-! ## secp256k1 KEM support (`Secp256k1KEM`) -/

/-- info: 'PqStealth.Erc8441.secp256k1KEM_publicKey_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms PqStealth.Erc8441.secp256k1KEM_publicKey_ne_zero


/-- info: 'PqStealth.mlkem768_unlinkAdvantage_le_three_mlwe_compressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem768_unlinkAdvantage_le_three_mlwe_compressed

/-- info: 'PqStealth.mlkem1024_unlinkAdvantage_le_three_mlwe_compressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms PqStealth.mlkem1024_unlinkAdvantage_le_three_mlwe_compressed

/-- info: 'PqStealth.mlkem1024_unlinkAdvantage_le_three_mlwe_compressed_hypotheses_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
  #print axioms PqStealth.mlkem1024_unlinkAdvantage_le_three_mlwe_compressed_hypotheses_inhabited

/-! ## KEM-generic unlinkability through a named reduction (`KEMProfile`) -/

/-- info: 'PqStealth.KEM.unlinkAdvantage_le_of_anoCca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.unlinkAdvantage_le_of_anoCca

/-- info: 'PqStealth.KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO

/-! ## Parallel-hybrid marginalization (`HybridKEM`) -/

/-- info: 'PqStealth.KEM.discard_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.discard_after

/-- info: 'PqStealth.KEM.discard_after₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.discard_after₂

/-- info: 'PqStealth.KEM.discard_dependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.discard_dependent

/-- info: 'PqStealth.KEM.parallel_keygen_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.parallel_keygen_snd

/-- info: 'PqStealth.KEM.parallel_encaps_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.parallel_encaps_snd

/-- info: 'PqStealth.KEM.parallel_twoKeygen_snd'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.parallel_twoKeygen_snd'

/-! ## The AND lower bound for parallel hybrids (`HybridKEM`) -/

/-- info: 'PqStealth.KEM.branch_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.branch_shape

/-- info: 'PqStealth.KEM.branch_true_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.branch_true_inner

/-- info: 'PqStealth.KEM.branch₂_marginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.branch₂_marginal

/-- info: 'PqStealth.KEM.anonAdvantage_parallel_eq₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_parallel_eq₂

/-- info: 'PqStealth.KEM.b1_branch_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.b1_branch_false

/-- info: 'PqStealth.KEM.b1_branch_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.b1_branch_true

/-- info: 'PqStealth.KEM.keygen_commute_encaps_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.keygen_commute_encaps_block

/-- info: 'PqStealth.KEM.b2_branch_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.b2_branch_true

/-- info: 'PqStealth.KEM.hybridBranch_true_false_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.hybridBranch_true_false_eq

/-- info: 'PqStealth.KEM.hybridBranch_false_false_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.hybridBranch_false_false_eq

/-- info: 'PqStealth.KEM.h₁_of_branch_relations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.h₁_of_branch_relations

/-- info: 'PqStealth.KEM.anonAdvantage_parallel_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_parallel_le_sum

/-! ## The classical free-rider hypothesis (`ANOAssumption`) -/
/-! ## The classical free-rider hypothesis (`HybridKEM`) -/

/-- info: 'PqStealth.CiphertextFreeRider' depends on axioms: [propext, Classical.choice, Quot.sound] -/

#guard_msgs (whitespace := lax) in #print axioms PqStealth.CiphertextFreeRider
/-! ## CCA hybrid real-game equivalence (`CCAHybridReal`) -/

/-- info: 'PqStealth.KEM.hybrid_ANO_CCA_Game_eq_gameReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.hybrid_ANO_CCA_Game_eq_gameReal

/-- info: 'PqStealth.KEM.anonAdvantage_eq_zero_of_freeRider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_eq_zero_of_freeRider

/-- info: 'PqStealth.KEM.b2_branch_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.b2_branch_false

/-- info: 'PqStealth.KEM.hybridBranch_true_true_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.hybridBranch_true_true_eq

/-- info: 'PqStealth.KEM.hybridBranch_freeRider₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.hybridBranch_freeRider₁

/-- info: 'PqStealth.KEM.anonAdvantage_parallel_le_of_freeRider₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_parallel_le_of_freeRider₁

/-- info: 'PqStealth.hybrid768_anonAdvantage_le_anoCca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.hybrid768_anonAdvantage_le_anoCca

/-- info: 'PqStealth.legacy768_scheme3_unlinkAdvantage_le_of_hybrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.legacy768_scheme3_unlinkAdvantage_le_of_hybrid

/-! ## `CiphertextFreeRider` controls (`ANOAssumption`) -/
/-! ## Hybrid ⊕ ML-KEM-768 anonymity down to MLWE (`HybridMLKEM`) -/

/-- info: 'PqStealth.KEM.mlkem768SprBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.mlkem768SprBound

/-- info: 'PqStealth.KEM.anonAdvantage_parallel_mlkem768_le_mlwe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_parallel_mlkem768_le_mlwe

/-- info: 'PqStealth.anonAdvantage_parallel_mlkem768_le_mlwe_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.anonAdvantage_parallel_mlkem768_le_mlwe_inhabited

/-! ## `CiphertextFreeRider` controls (`HybridKEM`) -/

/-- info: 'PqStealth.dhShapeKEM_freeRider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dhShapeKEM_freeRider

/-- info: 'PqStealth.pkEmbeddingKEM_not_freeRider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.pkEmbeddingKEM_not_freeRider

/-- info: 'PqStealth.KEM.anonAdvantage_parallel_le_sum_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_parallel_le_sum_uncond

/-! ## Bridge to VCVio's ANO games (`UpstreamANO`) -/

/-- info: 'PqStealth.KEM.ANO_CPA_Advantage_eq_upstream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ANO_CPA_Advantage_eq_upstream

/-- info: 'PqStealth.KEM.ANO_CCA_Advantage_eq_upstream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ANO_CCA_Advantage_eq_upstream

/-! ## The concrete ERC-8441 constant layer (`Erc8441Concrete`)

**Six** lemmas from that module are guarded here — the numeral and byte-length
identities. They are kernel `decide` proofs, hence the empty lists; a `native_decide` proof
would add a per-theorem `_native.native_decide.ax` axiom.

This is **not** an audit of the whole module. `Erc8441Concrete` carries ~50
declarations, including SHA-3/SHA-256 constructions and their round-trip and
length theorems; those are not guarded here. Spot-checked, the digest-length and
`natOfBE` lemmas depend only on `[propext, Classical.choice, Quot.sound]`, but
that is a check, not a guard — a regression there would not fail the build.

The replay rows of `Crypto/KAT` (seven theorems), the V1 rows of
`Erc8441VectorReplay` (`v101_offset_eq_base`, `v102_offset_big_endian`,
`v107_view_tag`) and every row of `Secp256k1CodecVectors` (decode, hash and
scalar-multiplication rows, and the Mathlib-level rows built on them) are
`decide +kernel` and guarded in section A at the end of this file
(`docs/proofs/sec2-and-kernel-evidence.md` has the per-row kernel times).

The genuinely un-auditable rows are the seven that still rest on
`native_decide`: `legacy768_v305_ikm_and_combiner`,
`legacy768_v306_combiner_parts`, `legacy768_v306b_viewing_pk_bound`,
`legacy768_v307_epk_bound`, `legacy768_v308_wire_shape` (`Erc8441VectorReplay`)
and `v306_mlkem1024Reference_combiner`, `v308_mlkem1024Reference_epkCt_packing`
(`MLKEM1024ReferenceChecks`). They hash or pack 1601- to 3294-byte inputs. The
kernel fails on a single hex string literal that long, and with the bytes
transported as a numeral or an array these rows still exceed 11 GB of kernel
memory within minutes (`docs/proofs/sec2-and-kernel-evidence.md`). A guard there
would assert kernel backing these rows do not have, so there is none, by design.
The `Secp256k1ScalarMul` bridge theorems are ordinary proofs, guarded below.
-/

/-- info: 'PqStealth.Erc8441.Secp256k1.n_lt_p' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.Secp256k1.n_lt_p

/-- info: 'PqStealth.Erc8441.domainSeparator_bytes_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.domainSeparator_bytes_length

/-- info: 'PqStealth.Erc8441.legacy768_ek_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.legacy768_ek_length

/-- info: 'PqStealth.Erc8441.legacy768_meta_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.legacy768_meta_length

/-- info: 'PqStealth.Erc8441.legacy768_announcement_payload_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.legacy768_announcement_payload_length

/-- info: 'PqStealth.Erc8441.ek_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ek_length

/-- info: 'PqStealth.Erc8441.meta_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.meta_length

/-- info: 'PqStealth.Erc8441.announcement_payload_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.announcement_payload_length

/-- info: 'PqStealth.Erc8441.seed_envelope_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.seed_envelope_length

/-! ## Textbook (EC)DH leg (`EcdhKEM`) -/

/-- info: 'PqStealth.KEM.ecdhKEM_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ecdhKEM_deterministic

/-- info: 'PqStealth.KEM.ecdhKEM_pkConsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ecdhKEM_pkConsistent

/-- info: 'PqStealth.KEM.ecdhKEM_freeRider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ecdhKEM_freeRider

/-- info: 'PqStealth.KEM.ecdhKEM_correctOnSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ecdhKEM_correctOnSupport

/-! ## Match-oracle (plaintext-checking) anonymity game -/

/-- info: 'PqStealth.KEM.ANO_PCA_Advantage_eq_ANO_CCA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ANO_PCA_Advantage_eq_ANO_CCA

/-! ## Unintended-key bound for ML-KEM (`UnintendedKeyMLKEM`) -/

/-- info: 'PqStealth.KEM.UKG_Advantage_le_jpred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.UKG_Advantage_le_jpred

/-! ## Random-oracle combiner hybrid (`HybridRO`) -/

/-- info: 'PqStealth.KEM.parallelROWith_eq_parallel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.parallelROWith_eq_parallel

/-- info: 'PqStealth.KEM.parallelROWith_perfectlyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.parallelROWith_perfectlyCorrect

/-- info: 'PqStealth.scheme3HybridKEMROWith_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3HybridKEMROWith_eq

/-- info: 'PqStealth.scheme3HybridKEMROWith_perfectlyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3HybridKEMROWith_perfectlyCorrect

/-! ## Combiner collision bound (`CombinerCollision`) -/

/-- info: 'PqStealth.KEM.combiner_collision_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.combiner_collision_le
/-- info: 'PqStealth.ecdh_hybrid768_anonAdvantage_le_anoCca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ecdh_hybrid768_anonAdvantage_le_anoCca

/-- info: 'PqStealth.Erc8441.hybridCombine_preimage_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.hybridCombine_preimage_injective

/-- info: 'PqStealth.Erc8441.generator_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.generator_equation

/-- info: 'PqStealth.Erc8441.generator_nonsingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.generator_nonsingular

/-- info: 'PqStealth.Erc8441.secp256k1KEM_freeRider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1KEM_freeRider

/-- info: 'PqStealth.Erc8441.secp256k1KEM_correctOnSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1KEM_correctOnSupport

/-- info: 'PqStealth.Erc8441.secp256k1_hybrid768_anonAdvantage_le_anoCca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1_hybrid768_anonAdvantage_le_anoCca

/-- info: 'PqStealth.Erc8441.vecToByteArray_size' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.vecToByteArray_size

/-- info: 'PqStealth.Erc8441.vecToByteArray_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.vecToByteArray_injective

/-- info: 'PqStealth.Erc8441.concreteCombine_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.concreteCombine_eq

/-- info: 'PqStealth.Erc8441.combineInput_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.combineInput_injective

/-- info: 'PqStealth.Erc8441.mlkem768EkPacker_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.mlkem768EkPacker_injOn

/-- info: 'PqStealth.Erc8441.mlkem768CtPacker_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.mlkem768CtPacker_injOn

/-- info: 'PqStealth.Erc8441.combinerPackers_injOn_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.combinerPackers_injOn_witness

/-- info: 'PqStealth.Erc8441.mlkem1024EkPacker_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.mlkem1024EkPacker_injOn

/-- info: 'PqStealth.Erc8441.mlkem1024CtPacker_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.mlkem1024CtPacker_injOn

/-- info: 'PqStealth.Erc8441.combinerPackers1024_injOn_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.combinerPackers1024_injOn_witness

/-- info: 'PqStealth.Erc8441.keygenFromSeed_mlkem1024_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.keygenFromSeed_mlkem1024_mem

/-- info: 'PqStealth.Erc8441.encrypt_mlkem1024_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.encrypt_mlkem1024_mem

/-- info: 'PqStealth.Erc8441.keygenInternal_mlkem1024_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.keygenInternal_mlkem1024_mem

/-- info: 'PqStealth.Erc8441.encapsInternal_mlkem1024_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.encapsInternal_mlkem1024_mem

/-- info: 'PqStealth.Erc8441.secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca

/-- info: 'PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le

/-- info: 'PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding

/-- info: 'PqStealth.unlinkAdvantage_withRetry_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.unlinkAdvantage_withRetry_le

/-- info: 'PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_retry
/-- info: 'PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_inhabited

/-- info: 'PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_inhabited

/-- info: 'PqStealth.rejectBound_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.rejectBound_one

/-- info: 'PqStealth.support_retryEncaps_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.support_retryEncaps_subset

/-- info: 'PqStealth.KEM.withRetry_correctOnSupport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.withRetry_correctOnSupport

/-- info: 'PqStealth.measureETVDist_bind_retryEncaps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.measureETVDist_bind_retryEncaps_le

/-- info: 'PqStealth.KEM.withRetry_deltaCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.withRetry_deltaCorrect

/-- info: 'PqStealth.falsePositiveRate_ofKEMFull_withRetry_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.falsePositiveRate_ofKEMFull_withRetry_le

/-- info: 'PqStealth.Erc8441.fpBytes_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.fpBytes_injective

/-- info: 'PqStealth.Erc8441.ethAddress_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ethAddress_size

/-- info: 'PqStealth.Erc8441.powMod_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.powMod_cast

/-- info: 'PqStealth.Erc8441.compressPoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.compressPoint_injective

/-- info: 'PqStealth.Erc8441.decompressPoint_compressPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decompressPoint_compressPoint

/-- info: 'PqStealth.Erc8441.decompressPoint_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decompressPoint_eq_some_iff

/-- info: 'PqStealth.Erc8441.CodecVectors.v312_nonpoint_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v312_nonpoint_rejected

/-- info: 'PqStealth.Erc8441.CodecVectors.v312_valid_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v312_valid_accepted

/-- info: 'PqStealth.Erc8441.CodecVectors.v303_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v303_points

/-- info: 'PqStealth.Erc8441.CodecVectors.v318_epk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v318_epk

/-- info: 'PqStealth.Erc8441.CodecVectors.v313_decode_uncompressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v313_decode_uncompressed

/-- info: 'PqStealth.Erc8441.fpInv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.fpInv_eq

/-- info: 'PqStealth.Erc8441.toXY_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.toXY_add

/-- info: 'PqStealth.Erc8441.toXY_nsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.toXY_nsmul

/-- info: 'PqStealth.Erc8441.secp256k1Packers1024_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1Packers1024_injOn

/-- info: 'PqStealth.Erc8441.erc8441_scheme3_mlkem1024_unlinkAdvantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_scheme3_mlkem1024_unlinkAdvantage_le

/-- info: 'PqStealth.Erc8441.erc8441_scheme3_mlkem1024_hypotheses_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_scheme3_mlkem1024_hypotheses_inhabited

/-- info: 'PqStealth.Erc8441.prEvent_uniform_offsetBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.prEvent_uniform_offsetBad

/-- info: 'PqStealth.auxKeyIndependence_le_blindingAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.auxKeyIndependence_le_blindingAdvantage

/-- info: 'PqStealth.secp256k1_blinding_hides_spendingKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.secp256k1_blinding_hides_spendingKey

/-- info: 'PqStealth.honestSpendingKeys_spendingPubOfScalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.honestSpendingKeys_spendingPubOfScalar

/-- info: 'PqStealth.secp256k1_scheme3_auxKeyIndependence_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.secp256k1_scheme3_auxKeyIndependence_le

/-- info: 'PqStealth.blindingAdvantage_eq_blindSampleAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.blindingAdvantage_eq_blindSampleAdvantage

/-- info: 'PqStealth.auxKeyIndependence_le_blindSampleAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.auxKeyIndependence_le_blindSampleAdvantage

/-- info: 'PqStealth.secp256k1_scheme3_auxKeyIndependence_le_blindSampleAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.secp256k1_scheme3_auxKeyIndependence_le_blindSampleAdvantage

/-- info: 'PqStealth.KEM.ANO_SPR_Term_eq_SPR_CCA_Advantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ANO_SPR_Term_eq_SPR_CCA_Advantage

/-- info: 'PqStealth.mlkem768_ANO_CCA_Advantage_le_SPR_CCA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem768_ANO_CCA_Advantage_le_SPR_CCA

/-- info: 'PqStealth.falsePositiveRate_ofKEMFull_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.falsePositiveRate_ofKEMFull_le

/-- info: 'PqStealth.scheme3_falsePositiveRate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3_falsePositiveRate_le

/-! ## Composable Scheme 3/Scheme 5 and carrier-agnostic transport adapters -/

/-- info: 'PqStealth.scheme5_complete_for_unique_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme5_complete_for_unique_candidate

/-- info: 'PqStealth.scheme5_v507_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme5_v507_sequence

/-- info: 'PqStealth.scheme3_to_scheme5_domain_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3_to_scheme5_domain_separation

/-- info: 'PqStealth.scheme3_match_reports_once' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3_match_reports_once

/-! ## A: SEC 2 facts and kernel-checked evidence

`Secp256k1Sec2` restates EthLib's proofs of the three SEC 2 facts (`Secp256k1.p_prime`,
`Secp256k1.n_prime`, `secp256k1_pointOrderDividesN`) and the point count; `Erc8441Sec2Closed`
restates the capstone with them discharged. The `Crypto/KAT`, `Erc8441VectorReplay` V1 and
`Secp256k1CodecVectors` rows below moved from `native_decide` to `decide +kernel`, so none carries a
native axiom. -/

/-- info: 'PqStealth.Erc8441.Secp256k1.p_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.Secp256k1.p_prime

/-- info: 'PqStealth.Erc8441.Secp256k1.n_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.Secp256k1.n_prime

/-- info: 'PqStealth.Erc8441.mulC_n_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.mulC_n_generator

/-- info: 'PqStealth.Erc8441.generator_nsmul_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.generator_nsmul_n

/-- info: 'PqStealth.Erc8441.addOrderOf_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.addOrderOf_generator

/-- info: 'PqStealth.Erc8441.secp256k1_natCard_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1_natCard_points

/-- info: 'PqStealth.Erc8441.secp256k1_pointOrderDividesN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1_pointOrderDividesN

/-- info: 'PqStealth.Crypto.KAT.sha256_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Crypto.KAT.sha256_empty

/-- info: 'PqStealth.Crypto.KAT.sha256_abc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Crypto.KAT.sha256_abc

/-- info: 'PqStealth.Crypto.KAT.sha256_erc_v101_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Crypto.KAT.sha256_erc_v101_base

/-- info: 'PqStealth.Crypto.KAT.sha3_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Crypto.KAT.sha3_empty

/-- info: 'PqStealth.Crypto.KAT.sha3_abc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Crypto.KAT.sha3_abc

/-- info: 'PqStealth.Crypto.KAT.sha3_erc_v305' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Crypto.KAT.sha3_erc_v305

/-- info: 'PqStealth.Crypto.KAT.keccak256_abc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Crypto.KAT.keccak256_abc

/-- info: 'PqStealth.Erc8441.VectorReplay.v101_offset_eq_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.VectorReplay.v101_offset_eq_base

/-- info: 'PqStealth.Erc8441.VectorReplay.v102_offset_big_endian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.VectorReplay.v102_offset_big_endian

/-- info: 'PqStealth.Erc8441.VectorReplay.v107_view_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.VectorReplay.v107_view_tag

/-- info: 'PqStealth.Erc8441.CodecVectors.v313_address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v313_address

/-- info: 'PqStealth.Erc8441.CodecVectors.v316_offset_and_address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v316_offset_and_address

/-- info: 'PqStealth.Erc8441.CodecVectors.v316_stealth_pk_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v316_stealth_pk_coords

/-- info: 'PqStealth.Erc8441.CodecVectors.v316_key_pairs_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v316_key_pairs_coords

/-- info: 'PqStealth.Erc8441.CodecVectors.v304_ecdh_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v304_ecdh_coords

/-- info: 'PqStealth.Erc8441.CodecVectors.v316_stealth_pk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v316_stealth_pk

/-- info: 'PqStealth.Erc8441.CodecVectors.v316_key_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v316_key_pairs

/-- info: 'PqStealth.Erc8441.CodecVectors.v304_ecdh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v304_ecdh

/-- info: 'PqStealth.Erc8441.CodecVectors.v316_erc8441StealthAddress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v316_erc8441StealthAddress

/-- info: 'PqStealth.Erc8441.CodecVectors.v304_xCoordBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.CodecVectors.v304_xCoordBytes

/-- info: 'PqStealth.Erc8441.erc8441_scheme3_mlkem1024_unlinkAdvantage_le_sec2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_scheme3_mlkem1024_unlinkAdvantage_le_sec2

/-- info: 'PqStealth.Erc8441.erc8441_scheme3_mlkem1024_hypotheses_inhabited_sec2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_scheme3_mlkem1024_hypotheses_inhabited_sec2

/-! ## C: ERC sender, ERC scanner, attempt count, scanner timing -/

/-- info: 'PqStealth.ercEncapsMeasure_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ercEncapsMeasure_invalid

/-- info: 'PqStealth.isProbabilityMeasure_ercEncapsMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.isProbabilityMeasure_ercEncapsMeasure

/-- info: 'PqStealth.abs_ercEncapsMeasure_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.abs_ercEncapsMeasure_sub_le

/-- info: 'PqStealth.abs_retryEncaps_sub_ercEncapsMeasure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.abs_retryEncaps_sub_ercEncapsMeasure_le

/-- info: 'PqStealth.retry_tendsto_erc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.retry_tendsto_erc

/-- info: 'PqStealth.ercUnlinkAdvantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ercUnlinkAdvantage_le

/-- info: 'PqStealth.Erc8441.erc8441_scheme3_mlkem1024_ercSampler_unlinkAdvantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_scheme3_mlkem1024_ercSampler_unlinkAdvantage_le

/-- info: 'PqStealth.fst_map_retryEncapsCount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.fst_map_retryEncapsCount

/-- info: 'PqStealth.unlinkAdvantage_withRetryCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.unlinkAdvantage_withRetryCount_le

/-- info: 'PqStealth.scan_ofKEMFullValid_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scan_ofKEMFullValid_le

/-- info: 'PqStealth.falsePositiveRate_ofKEMFullValid_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.falsePositiveRate_ofKEMFullValid_le

/-- info: 'PqStealth.completeWithin_ofKEMFullValid_withRetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.completeWithin_ofKEMFullValid_withRetry

/-- info: 'PqStealth.ercCorrectMeasure_false_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ercCorrectMeasure_false_le

/-- info: 'PqStealth.scan_scheme3Erc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scan_scheme3Erc_le

/-- info: 'PqStealth.falsePositiveRate_scheme3Erc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.falsePositiveRate_scheme3Erc_le

/-- info: 'PqStealth.falsePositiveRate_scheme3Erc_le_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.falsePositiveRate_scheme3Erc_le_named

/-- info: 'PqStealth.unlinkAdvantage_scheme3Erc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.unlinkAdvantage_scheme3Erc_eq

/-- info: 'PqStealth.scheme3Erc_completeWithin_withRetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3Erc_completeWithin_withRetry

/-- info: 'PqStealth.scheme3Erc_ercCorrectMeasure_false_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3Erc_ercCorrectMeasure_false_le

/-- info: 'PqStealth.scan_scheme3Erc_eq_stage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scan_scheme3Erc_eq_stage

/-- info: 'PqStealth.KEM.ANO_STAGE_Advantage_eq_ANO_CCA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ANO_STAGE_Advantage_eq_ANO_CCA

/-- info: 'PqStealth.unlinkAdvantage_ofKEMFullValid_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.unlinkAdvantage_ofKEMFullValid_eq

/-- info: 'PqStealth.abs_ercUnlinkBranch_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.abs_ercUnlinkBranch_sub_le

/-- info: 'PqStealth.measureETVDist_retryEncapsCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.measureETVDist_retryEncapsCount_le

/-- info: 'PqStealth.isProbabilityMeasure_ercUnlinkBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.isProbabilityMeasure_ercUnlinkBranch

/-- info: 'PqStealth.deltaCorrect_rejectBound_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.deltaCorrect_rejectBound_inhabited

/-- info: 'PqStealth.Erc8441.falsePositiveRate_erc8441Scheme3Erc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.falsePositiveRate_erc8441Scheme3Erc_le

/-- info: 'PqStealth.Erc8441.falsePositiveRate_erc8441Scheme3Erc_le_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.falsePositiveRate_erc8441Scheme3Erc_le_plain

/-- info: 'PqStealth.Erc8441.unlinkAdvantage_erc8441Scheme3Erc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.unlinkAdvantage_erc8441Scheme3Erc_eq

/-- info: 'PqStealth.Erc8441.erc8441Scheme3Erc_completeWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441Scheme3Erc_completeWithin

/-- info: 'PqStealth.Erc8441.erc8441Scheme3Erc_ercCorrectMeasure_false_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441Scheme3Erc_ercCorrectMeasure_false_le

/-- info: 'PqStealth.Erc8441.scan_erc8441Scheme3Erc_eq_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.scan_erc8441Scheme3Erc_eq_stage

/-- info: 'PqStealth.KEM.ANO_COST_Advantage_eq_ANO_STAGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ANO_COST_Advantage_eq_ANO_STAGE

/-- info: 'PqStealth.KEM.ANO_COST_Advantage_eq_ANO_CCA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.ANO_COST_Advantage_eq_ANO_CCA

/-- info: 'PqStealth.scan_scheme3Erc_withRetry_eq_stage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scan_scheme3Erc_withRetry_eq_stage

/-- info: 'PqStealth.KEM.stoOfDecaps_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.stoOfDecaps_real

/-- info: 'PqStealth.KEM.stoOfDecaps_masked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.stoOfDecaps_masked

/-- info: 'PqStealth.KEM.simulateQ_costToStageImpl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.simulateQ_costToStageImpl

/-- info: 'PqStealth.stoOfDecaps_scheme3ScanStage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.stoOfDecaps_scheme3ScanStage

/-- info: 'PqStealth.stoOfDecaps_scheme3ScanStage_masked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.stoOfDecaps_scheme3ScanStage_masked

/-- info: 'PqStealth.costOfStage_scheme3ScanStage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.costOfStage_scheme3ScanStage

/-! ## D: ERC-8441 byte layer, scanner and byte-to-game bridges

`Scheme3Bytes` (codecs, `ekCheck`, `seedSplit`, `offsetOfBase`, `scanBytes`), `Scheme3BytesGame`
(scanner, combiner, passive-game and combiner-ROM bridges) and the kernel-checked rows of
`Erc8441WireVectors`. Nine rows of `Erc8441WireVectors` that hash or split the 1601- and
1634-byte fields are `native_decide` (kernel memory; the measurements are in the module docstring) and are not guarded; the
module docstring lists them. -/

/-- info: 'PqStealth.Erc8441.decodePoint_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodePoint_eq_some_iff

/-- info: 'PqStealth.Erc8441.decodeMetaAddress_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeMetaAddress_eq_some_iff

/-- info: 'PqStealth.Erc8441.decodeMetaAddress_encodeMetaAddress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeMetaAddress_encodeMetaAddress

/-- info: 'PqStealth.Erc8441.encodeMetaAddress_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.encodeMetaAddress_of_decode

/-- info: 'PqStealth.Erc8441.decodeMetaAddress_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeMetaAddress_size

/-- info: 'PqStealth.Erc8441.ekCheck_keygenInternal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ekCheck_keygenInternal

/-- info: 'PqStealth.Erc8441.decodeAnnouncement_encodeAnnouncement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeAnnouncement_encodeAnnouncement

/-- info: 'PqStealth.Erc8441.scanBytes_of_schemeId_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.scanBytes_of_schemeId_ne

/-- info: 'PqStealth.Erc8441.scanBytes_eq_skipEntry_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.scanBytes_eq_skipEntry_iff

/-- info: 'PqStealth.Erc8441.scanBytes_metadata_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.scanBytes_metadata_congr

/-- info: 'PqStealth.Erc8441.scan_erc8441_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.scan_erc8441_eq

/-- info: 'PqStealth.Erc8441.true_mem_support_scan_erc8441_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.true_mem_support_scan_erc8441_iff

/-- info: 'PqStealth.Erc8441.scanFromSecret_eq_matched_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.scanFromSecret_eq_matched_iff

/-- info: 'PqStealth.Erc8441.scanSecret_eq_concreteCombine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.scanSecret_eq_concreteCombine

/-- info: 'PqStealth.Erc8441.decodeAnnouncement_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeAnnouncement_sound

/-- info: 'PqStealth.Erc8441.decoded_combineInput_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decoded_combineInput_injective

/-- info: 'PqStealth.Erc8441.scanBytes_encodeAnnouncement_eq_matched_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.scanBytes_encodeAnnouncement_eq_matched_iff

/-- info: 'PqStealth.Erc8441.unlinkAdvantage_onBytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.unlinkAdvantage_onBytes_eq

/-- info: 'PqStealth.Erc8441.decodeMetaAddress_keygen_erc8441' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeMetaAddress_keygen_erc8441

/-- info: 'PqStealth.Erc8441.erc8441_scheme3_mlkem1024_byteUnlinkAdvantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_scheme3_mlkem1024_byteUnlinkAdvantage_le

/-- info: 'PqStealth.Erc8441.spendingPubOfScalar_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.spendingPubOfScalar_ne_zero

/-- info: 'PqStealth.Erc8441.erc8441_scheme3_mlkem1024_byte_hypotheses_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_scheme3_mlkem1024_byte_hypotheses_inhabited

/-- info: 'PqStealth.Erc8441.erc8441CombinerPreimage_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441CombinerPreimage_injOn

/-- info: 'PqStealth.Erc8441.not_clash_erc8441CombinerEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.not_clash_erc8441CombinerEncoding

/-- info: 'PqStealth.Erc8441.erc8441_combiner_bytesRO_le_typedRO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_combiner_bytesRO_le_typedRO

/-- info: 'PqStealth.Erc8441.offsetScalar_eq_offsetOfBase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.offsetScalar_eq_offsetOfBase

/-- info: 'PqStealth.Erc8441.decodeScalar_eq_none_of_size_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeScalar_eq_none_of_size_ne

/-- info: 'PqStealth.Erc8441.decodeScalar_bytesBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeScalar_bytesBE

/-- info: 'PqStealth.Erc8441.seedSplit_eq_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.seedSplit_eq_ok

/-- info: 'PqStealth.Erc8441.WireVectors.v103_base_zero_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v103_base_zero_rejected

/-- info: 'PqStealth.Erc8441.WireVectors.v104_base_n_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v104_base_n_rejected

/-- info: 'PqStealth.Erc8441.WireVectors.v105_base_n_minus_one_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v105_base_n_minus_one_accepted

/-- info: 'PqStealth.Erc8441.WireVectors.v301_seed_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v301_seed_length

/-- info: 'PqStealth.Erc8441.WireVectors.v302_equal_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v302_equal_component

/-- info: 'PqStealth.Erc8441.WireVectors.v302a_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v302a_accepted

/-- info: 'PqStealth.Erc8441.WireVectors.v310_scalar_ranges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v310_scalar_ranges

/-- info: 'PqStealth.Erc8441.WireVectors.v309_secp256k1_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v309_secp256k1_keys

/-- info: 'PqStealth.Erc8441.WireVectors.v308a_metadata_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v308a_metadata_heads

/-- info: 'PqStealth.Erc8441.WireVectors.v308a_metadata_same_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v308a_metadata_same_outcome

/-- info: 'PqStealth.Erc8441.erc8441_combiner_bytesRO_evalDistEq_typedRO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_combiner_bytesRO_evalDistEq_typedRO

/-- info: 'PqStealth.Erc8441.erc8441_combiner_bytesRO_hypotheses_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_combiner_bytesRO_hypotheses_inhabited

/-- info: 'PqStealth.Erc8441.erc8441CombinerEncoding_typedCache_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441CombinerEncoding_typedCache_mem

/-- info: 'PqStealth.Erc8441.exists_mem_erc8441CombinerDomain_preimage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.exists_mem_erc8441CombinerDomain_preimage_eq

/-- info: 'PqStealth.Erc8441.erc8441CombinerEncoding_route_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441CombinerEncoding_route_mem

/-- info: 'PqStealth.Erc8441.erc8441CombinerEncoding_route_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441CombinerEncoding_route_preimage

/-- info: 'PqStealth.Erc8441.evalDistEq_of_forall_prEvent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.evalDistEq_of_forall_prEvent_le

/-- info: 'PqStealth.Erc8441.WireVectors.v303_meta_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v303_meta_rejected

/-- info: 'PqStealth.Erc8441.WireVectors.v315_entry_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v315_entry_checks

/-- info: 'PqStealth.Erc8441.WireVectors.v315_skip_at_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v315_skip_at_entry

/-- info: 'PqStealth.Erc8441.WireVectors.v318_entry_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v318_entry_checks

/-- info: 'PqStealth.Erc8441.WireVectors.v318_skip_at_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.WireVectors.v318_skip_at_entry

/-! ## E: hybrid ANO-CCA and match-oracle bounds (`CCAHybridBound`, `CCAHybridMLKEM1024`) -/

/-- info: 'PqStealth.KEM.boolDist_gameReal_gameFresh_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.boolDist_gameReal_gameFresh_le

/-- info: 'PqStealth.KEM.gameFresh_eqd_gameSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.gameFresh_eqd_gameSim

/-- info: 'PqStealth.KEM.anoGame_reductionB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anoGame_reductionB

/-- info: 'PqStealth.KEM.prEvent_keyEq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.prEvent_keyEq_eq

/-- info: 'PqStealth.KEM.prEvent_preHit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.prEvent_preHit_le

/-- info: 'PqStealth.KEM.prEvent_decFail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.prEvent_decFail_le

/-- info: 'PqStealth.KEM.prEvent_hitKey_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.prEvent_hitKey_le

/-- info: 'PqStealth.KEM.prEvent_hitOther_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.prEvent_hitOther_eq

/-- info: 'PqStealth.KEM.hybrid_ANO_CCA_Advantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.hybrid_ANO_CCA_Advantage_le

/-- info: 'PqStealth.KEM.hybrid_ANO_CCA_Advantage_le_of_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.hybrid_ANO_CCA_Advantage_le_of_realizes

/-- info: 'PqStealth.KEM.TableOracle.uniform_realizes_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.TableOracle.uniform_realizes_rom

/-- info: 'PqStealth.mlkem1024_hybrid_ANO_CCA_table_hypotheses_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_hybrid_ANO_CCA_table_hypotheses_inhabited

/-- info: 'PqStealth.KEM.hybrid_ANO_PCA_Advantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.hybrid_ANO_PCA_Advantage_le

/-- info: 'PqStealth.secp256k1KEM_publicKeyBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.secp256k1KEM_publicKeyBound

/-- info: 'PqStealth.mlkem1024KEM_publicKeyBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024KEM_publicKeyBound

/-- info: 'PqStealth.mlkem1024_hybrid_ANO_CCA_Advantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_hybrid_ANO_CCA_Advantage_le

/-- info: 'PqStealth.mlkem1024_hybrid_ANO_PCA_Advantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_hybrid_ANO_PCA_Advantage_le

/-- info: 'PqStealth.mlkem1024_hybrid_ANO_CCA_hypotheses_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_hybrid_ANO_CCA_hypotheses_inhabited

/-- info: 'PqStealth.KEM.hybrid_ANO_STAGE_Advantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.hybrid_ANO_STAGE_Advantage_le

/-- info: 'PqStealth.mlkem1024_hybrid_ANO_STAGE_Advantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_hybrid_ANO_STAGE_Advantage_le

/-- info: 'PqStealth.mlkem1024_hybrid_ANO_CCA_Advantage_le_sec2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_hybrid_ANO_CCA_Advantage_le_sec2

/-- info: 'PqStealth.mlkem1024_hybrid_ANO_CCA_hypotheses_inhabited_sec2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_hybrid_ANO_CCA_hypotheses_inhabited_sec2

/-! ## B: scheme 3 with random-oracle hashes, and the key-collision term

`Scheme3ROMDetection` (false positives on honest announcements, the identity point),
`Secp256k1KeyCollision`, and `Scheme3ROMUnlink` (the unlinkability bound for `romUnlinkExp`). -/

/-- info: 'PqStealth.Erc8441.prEvent_romFalsePositiveExp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.prEvent_romFalsePositiveExp_le

/-- info: 'PqStealth.Erc8441.erc8441_scheme3_rom_falsePositiveRate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_scheme3_rom_falsePositiveRate_le

/-- info: 'PqStealth.Erc8441.erc8441_scheme3_rom_falsePositiveRate_le_sec2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_scheme3_rom_falsePositiveRate_le_sec2

/-- info: 'PqStealth.Erc8441.romStealthPoint_eq_zero_prob_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.romStealthPoint_eq_zero_prob_le

/-- info: 'PqStealth.Erc8441.romStealthPoint_offsetTotal_eq_zero_prob_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.romStealthPoint_offsetTotal_eq_zero_prob_le

/-- info: 'PqStealth.KEM.keyCollisionProb_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.keyCollisionProb_eq_mul

/-- info: 'PqStealth.Erc8441.secp256k1KEM_keygen_pk_eq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1KEM_keygen_pk_eq_le

/-- info: 'PqStealth.Erc8441.secp256k1KEM_keyCollisionProb_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1KEM_keyCollisionProb_le

/-- info: 'PqStealth.Erc8441.secp256k1KEM_keyCollisionProb_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1KEM_keyCollisionProb_le_mul

/-- info: 'PqStealth.Erc8441.erc8441_scheme3_rom_unlinkAdvantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_scheme3_rom_unlinkAdvantage_le

/-- info: 'PqStealth.Erc8441.erc8441_scheme3_rom_unlinkAdvantage_le_sec2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_scheme3_rom_unlinkAdvantage_le_sec2

/-- info: 'PqStealth.Erc8441.erc8441_scheme3_rom_hypotheses_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.erc8441_scheme3_rom_hypotheses_inhabited

/-- info: 'PqStealth.Erc8441.boolDistAdvantage_romG0Exp_romG4Exp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.boolDistAdvantage_romG0Exp_romG4Exp_le

/-- info: 'PqStealth.mlkem1024_hybrid_ANO_CCA_Advantage_le_keyCollision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_hybrid_ANO_CCA_Advantage_le_keyCollision

/-! ## F: the ERC-5564 methods of §2.8

`Erc8441Methods`: `generateStealthAddress`, `checkStealthAddress` and `computeStealthKey`
at the ERC's byte interface, the error-versus-`false` discipline, the bridge to the
scanner, and the sender/scanner agreement. ML-KEM-1024 is the `KemOps` parameter. -/

/-- info: 'PqStealth.Erc8441.checkStealthAddress_isOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.checkStealthAddress_isOk

/-- info: 'PqStealth.Erc8441.checkStealthAddress_eq_error_of_viewingKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.checkStealthAddress_eq_error_of_viewingKey

/-- info: 'PqStealth.Erc8441.checkStealthAddress_eq_error_of_spendingPubKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.checkStealthAddress_eq_error_of_spendingPubKey

/-- info: 'PqStealth.Erc8441.scanBytes_eq_matched_iff_checkStealthAddress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.scanBytes_eq_matched_iff_checkStealthAddress

/-- info: 'PqStealth.Erc8441.computeStealthKey_eq_error_spendingScalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.computeStealthKey_eq_error_spendingScalar

/-- info: 'PqStealth.Erc8441.computeStealthKey_eq_error_of_spendingKey_size_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.computeStealthKey_eq_error_of_spendingKey_size_ne

/-- info: 'PqStealth.Erc8441.computeStealthKey_eq_error_of_size_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.computeStealthKey_eq_error_of_size_ne

/-- info: 'PqStealth.Erc8441.computeStealthKey_address_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.computeStealthKey_address_eq

/-- info: 'PqStealth.Erc8441.masterOfStealthKey_computeStealthKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.masterOfStealthKey_computeStealthKey

/-- info: 'PqStealth.Erc8441.computeStealthKey_isOk_iff_checkStealthAddress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.computeStealthKey_isOk_iff_checkStealthAddress

/-- info: 'PqStealth.Erc8441.scanBytes_generateStealthAddress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.scanBytes_generateStealthAddress

/-- info: 'PqStealth.Erc8441.scanBytes_generateStealthAddress_hypotheses_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.scanBytes_generateStealthAddress_hypotheses_inhabited

/-! ## The Lean package in the assets of ERC-8441 (`ErcModelCurve`, `ErcModelAgreement`,
`ErcModelScan`, `ErcModelMetaAddress`, `ErcModelEkCheck`, `ErcModelSender`,
`ErcModelMethods`) -/

/-- info: 'PqStealth.Erc8441.ErcModel.add_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.add_coords

/-- info: 'PqStealth.Erc8441.ErcModel.mul_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.mul_coords

/-- info: 'PqStealth.Erc8441.ErcModel.decompress_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.decompress_compress

/-- info: 'PqStealth.Erc8441.ErcModel.scan_sender' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.scan_sender

/-- info: 'PqStealth.Erc8441.ErcModel.checkStealthAddress_sender' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.checkStealthAddress_sender

/-- info: 'PqStealth.Erc8441.ErcModel.computeStealthKey_sender' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.computeStealthKey_sender

/-- info: 'PqStealth.Erc8441.ErcModel.payment_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.payment_roundtrip

/-- info: 'PqStealth.Erc8441.ErcModel.payment_roundtrip_hypotheses_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.payment_roundtrip_hypotheses_inhabited

/-- info: 'PqStealth.Erc8441.ErcModel.decompress_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.decompress_bytes

/-- info: 'PqStealth.Erc8441.ErcModel.outcome_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.outcome_scan

/-- info: 'PqStealth.Erc8441.ErcModel.scan_found_iff_scanBytes_matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.scan_found_iff_scanBytes_matched

/-- info: 'PqStealth.Erc8441.ErcModel.outcome_scan_hypotheses_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.outcome_scan_hypotheses_inhabited

/-- info: 'PqStealth.Erc8441.ErcModel.decode_meta_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.decode_meta_bytes

/-- info: 'PqStealth.Erc8441.ErcModel.bind_scanner_eq_scannerKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.bind_scanner_eq_scannerKeys

/-- info: 'PqStealth.Erc8441.ErcModel.outcome_scan_of_bind_scanner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.outcome_scan_of_bind_scanner

/-- info: 'PqStealth.Erc8441.ErcModel.outcome_scan_of_bind_scanner_hypotheses_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.outcome_scan_of_bind_scanner_hypotheses_inhabited

/-- info: 'PqStealth.Erc8441.ErcModel.reencode_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.reencode_eq_iff

/-- info: 'PqStealth.Erc8441.ErcModel.ek_check_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.ek_check_bytes

/-- info: 'PqStealth.Erc8441.ErcModel.ek_check_of_decodeMetaAddress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.ek_check_of_decodeMetaAddress

/-- info: 'PqStealth.Erc8441.ErcModel.sender_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.sender_bytes

/-- info: 'PqStealth.Erc8441.ErcModel.generateStealthAddress_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.generateStealthAddress_bytes

/-- info: 'PqStealth.Erc8441.ErcModel.sender_bytes_hypothesis_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.sender_bytes_hypothesis_inhabited

/-- info: 'PqStealth.Erc8441.ErcModel.decode_tracking_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.decode_tracking_bytes

/-- info: 'PqStealth.Erc8441.ErcModel.checkStealthAddress_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.checkStealthAddress_bytes

/-- info: 'PqStealth.Erc8441.ErcModel.computeStealthKey_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.computeStealthKey_bytes

/-- info: 'PqStealth.Erc8441.ErcModel.sameRecipientKem_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.ErcModel.sameRecipientKem_inhabited
