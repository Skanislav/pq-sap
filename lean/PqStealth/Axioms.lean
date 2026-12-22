import PqStealth.Erc8441.AddressBlinding
import PqStealth.Erc8441.Erc8441Concrete
import PqStealth.Erc8441.HybridCombineInj
import PqStealth.Erc8441.HybridCombineLink
import PqStealth.Erc8441.OffsetDigest
import PqStealth.Erc8441.OffsetRetry
import PqStealth.Erc8441.Scheme3Secp256k1Concrete
import PqStealth.Erc8441.Secp256k1Codec
import PqStealth.Erc8441.Secp256k1CodecVectors
import PqStealth.Erc8441.Secp256k1KEM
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

/-!
# Build-checked axiom audit

`#print axioms t` lists the axioms in `t`'s dependency cone; any `sorry` in that
cone adds `sorryAx`. Wrapping it in `#guard_msgs` turns the printed list into an
assertion, so a mismatch is a compile ERROR rather than an `info:` line someone
has to read. This module imports the whole development and the root imports it,
so `lake build` fails the moment a headline theorem gains a `sorry` or an axiom.

The expected lists are the ones actually observed, not a uniform aspiration:
the pure-algebra facts need only `propext`, the DKSAP key-recovery pair needs
`propext` and `Quot.sound`. Freezing each theorem's own list is what makes a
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
identities. They were `native_decide`, which adds a per-theorem
`_native.native_decide.ax` axiom, invisible to this audit because the module was
not imported here; they are now kernel `decide`, hence the empty lists.

This is **not** an audit of the whole module. `Erc8441Concrete` carries ~50
declarations, including SHA-3/SHA-256 constructions and their round-trip and
length theorems; those are not guarded here. Spot-checked, the digest-length and
`natOfBE` lemmas depend only on `[propext, Classical.choice, Quot.sound]`, but
that is a check, not a guard — a regression there would not fail the build.

The genuinely un-auditable parts are `Crypto/KAT` (seven theorems),
`Erc8441VectorReplay` (eight theorems), and the hash and scalar-multiplication
rows of `Secp256k1CodecVectors` (`v313_address`, `v316_offset_and_address`,
`v316_stealth_pk_coords`, `v316_key_pairs_coords`, `v304_ecdh_coords`, and the
Mathlib-level `v316_stealth_pk`, `v316_key_pairs`, `v304_ecdh`,
`v316_erc8441StealthAddress`, `v304_xCoordBytes` built on them). All of them rest
on `native_decide`, over SHA-256/SHA3-256/keccak256 or 256-bit scalar
multiplications that `decide` cannot reduce in reasonable time. A guard there would
assert kernel backing the kernel cannot give, so there is none, by design. The
decode-only rows of `Secp256k1CodecVectors` are `decide +kernel`, and the
`Secp256k1ScalarMul` bridge theorems are ordinary proofs; both are guarded below.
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
