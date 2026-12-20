import PqStealth.Blinding
import PqStealth.Invariants
import PqStealth.Games
import PqStealth.KEMAnonymity
import PqStealth.UpstreamANO
import PqStealth.MatchOracle
import PqStealth.HybridKEM
import PqStealth.Scheme3
import PqStealth.Scheme3ROGameBridge
import PqStealth.ANOAssumption
import PqStealth.Scheme3Wire
import PqStealth.EcdhKEM
import PqStealth.EcdhHybrid768
import PqStealth.HybridCombineInj
import PqStealth.Secp256k1KEM
import PqStealth.Secp256k1Codec
import PqStealth.SecpHybridCombineLink
import PqStealth.HybridCombineLink
import PqStealth.HybridRO
import PqStealth.SHA3ROGameLink
import PqStealth.ByteTupleROGame
import PqStealth.Scheme3ROSecurity
import PqStealth.Scheme3ROSecurityJoin
import PqStealth.Scheme3ROByteJoin
import PqStealth.SharedSecretHiding
import PqStealth.AnonymityFromSPR
import PqStealth.MLKEM
import PqStealth.SPRTwoHop
import PqStealth.ClosedUnlinkability
import PqStealth.HybridMLKEM
import PqStealth.Reorder
import PqStealth.KEMProfile
import PqStealth.Erc8441Concrete

import PqStealth.UnintendedKeyMLKEM
import PqStealth.CombinerCollision
import PqStealth.Erc8441VectorExtras
import PqStealth.Erc8441EnvelopeReplay
import PqStealth.Erc8441AddressReplay
import PqStealth.Erc8441SeedReplay
import PqStealth.Erc8441MetaValidationReplay
import PqStealth.Erc8441MLKEMValidationReplay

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

/-! ## Fixed-combiner scheme-3 game transport (`Scheme3ROGameBridge`) -/

/-- info: 'PqStealth.scheme3ROWith_unlinkExp_eq_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3ROWith_unlinkExp_eq_parallel

/-- info: 'PqStealth.scheme3ROWith_anonAdvantage_eq_parallel_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3ROWith_anonAdvantage_eq_parallel_reduced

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

/-- info: 'PqStealth.mlkem768_unlinkAdvantage_le_three_mlwe_compressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem768_unlinkAdvantage_le_three_mlwe_compressed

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

/-- info: 'PqStealth.scheme3_unlinkAdvantage_le_of_hybrid768' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3_unlinkAdvantage_le_of_hybrid768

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
`Erc8441VectorReplay` (eleven vector theorems), `Erc8441VectorExtras`
(three theorems), `Erc8441EnvelopeReplay` (three vector theorems), and
`Erc8441AddressReplay` (one address theorem), `Erc8441SeedReplay`
(four seed theorems), `Erc8441MetaValidationReplay` (three validation-vector
theorems), and `Erc8441MLKEMValidationReplay` (three ML-KEM key-validation
theorems).
They use `native_decide` over hash, byte, and key-validation operations that
`decide` cannot practically reduce.
A guard there would assert kernel backing the kernel cannot give, so there is
none, by design.
-/

/-- info: 'PqStealth.Erc8441.Secp256k1.n_lt_p' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.Secp256k1.n_lt_p

/-- info: 'PqStealth.Erc8441.domainSeparator_bytes_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.domainSeparator_bytes_length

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

/-- info: 'PqStealth.Erc8441.decodeCompressedCoords_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeCompressedCoords_sound

/-- info: 'PqStealth.Erc8441.decodeCompressedCoords_wrong_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeCompressedCoords_wrong_size

/-- info: 'PqStealth.Erc8441.decodeCompressedCoords_bad_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeCompressedCoords_bad_prefix

/-- info: 'PqStealth.Erc8441.decodeCompressedCoords_x_out_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeCompressedCoords_x_out_of_range

/-- info: 'PqStealth.Erc8441.decodeCompressedCoords_no_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeCompressedCoords_no_root

/-- info: 'PqStealth.Erc8441.decodeCompressedCoords_encode_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.decodeCompressedCoords_encode_point

/-- info: 'PqStealth.Erc8441.generator_codec_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.generator_codec_roundtrip

/-- info: 'PqStealth.Erc8441.secpMlkem768Combine_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secpMlkem768Combine_bytes

/-- info: 'PqStealth.Erc8441.secpMlkem768_anonAdvantage_le_anoCca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secpMlkem768_anonAdvantage_le_anoCca

/-- info: 'PqStealth.scheme3HybridKEMROWith_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3HybridKEMROWith_eq

/-- info: 'PqStealth.scheme3HybridKEMROWith_perfectlyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3HybridKEMROWith_perfectlyCorrect

/-! ## Combiner collision bound (`CombinerCollision`) -/

/-- info: 'PqStealth.KEM.combiner_collision_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.combiner_collision_le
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

/-- info: 'PqStealth.Erc8441.combinerPackers768_injOn_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.combinerPackers768_injOn_witness

/-- info: 'PqStealth.Erc8441.secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca

/-! ## Idealized SHA3 random-oracle game (`SHA3ROGameLink`) -/

/-- info: 'PqStealth.KEM.sampledCombinerGame_eq_lazy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.sampledCombinerGame_eq_lazy

/-- info: 'PqStealth.KEM.repeatedSHA3Game_eq_lazy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.repeatedSHA3Game_eq_lazy

/-! ## Adaptive byte-preimage and tuple random-oracle games (`ByteTupleROGame`) -/

/-- info: 'PqStealth.ByteTupleROGame.adaptive_evalDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ByteTupleROGame.adaptive_evalDist

/-- info: 'PqStealth.ByteTupleROGame.combiner_adaptive_evalDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ByteTupleROGame.combiner_adaptive_evalDist

/-- info: 'PqStealth.ByteTupleROGame.mlkem768_adaptive_evalDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ByteTupleROGame.mlkem768_adaptive_evalDist

/-! ## Passive shared-oracle security and announcement joins -/

/-- info: 'PqStealth.Scheme3ROSecurity.hitProbability_ideal_le_ecdh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROSecurity.hitProbability_ideal_le_ecdh

/-- info: 'PqStealth.Scheme3ROSecurity.hitProbability_ideal_le_mlkem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROSecurity.hitProbability_ideal_le_mlkem

/-- info: 'PqStealth.Scheme3ROSecurity.experiment_real_ideal_tv_le_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROSecurity.experiment_real_ideal_tv_le_min

/-- info: 'PqStealth.Scheme3ROSecurityJoin.announcement_unlinkAdvantage_le_indCpa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROSecurityJoin.announcement_unlinkAdvantage_le_indCpa

/-- info: 'PqStealth.Scheme3ROSecurityJoin.announcement_sampled_constant_eq_lazy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROSecurityJoin.announcement_sampled_constant_eq_lazy

/-- info: 'PqStealth.Scheme3ROSecurityJoin.oracleAnnouncementExperiment_eq_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROSecurityJoin.oracleAnnouncementExperiment_eq_real

/-- info: 'PqStealth.Scheme3ROSecurityJoin.oracleAnnouncementExperiment_real_ideal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROSecurityJoin.oracleAnnouncementExperiment_real_ideal_le

/-- info: 'PqStealth.Scheme3ROByteJoin768.byteAnnouncement_eq_oracleAnnouncement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROByteJoin768.byteAnnouncement_eq_oracleAnnouncement

/-- info: 'PqStealth.Scheme3ROByteJoin768.byteAnnouncement_eq_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROByteJoin768.byteAnnouncement_eq_real

/-! ## ML-KEM-1024 reference profile

The byte-game guards cover the supported-query transport for an abstract
byte-typed ECDH KEM, not a concrete secp256k1 byte-encoding bridge.
-/

/-- info: 'PqStealth.mlkem1024KEM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024KEM

/-- info: 'PqStealth.mlkem1024_decaps_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_decaps_total

/-- info: 'PqStealth.mlkem1024_scan_is_total_and_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mlkem1024_scan_is_total_and_pure

/-- info: 'PqStealth.scheme3_ephemeralPubKey_length_eq_1601' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3_ephemeralPubKey_length_eq_1601

/-- info: 'PqStealth.scheme3_metaAddress_length_eq_1634' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3_metaAddress_length_eq_1634

/-- info: 'PqStealth.Erc8441.combiner_preimage_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.combiner_preimage_length

example : 1568 = 4 * 384 + 32 := PqStealth.Erc8441.ek_length
example : 1634 = 33 + 33 + 1568 := PqStealth.Erc8441.meta_length
example : 1601 = 33 + 1568 := PqStealth.Erc8441.announcement_payload_length
example : 3294 = 28 + 32 + 32 + 33 + 1568 + 33 + 1568 :=
  PqStealth.Erc8441.combiner_preimage_length

/-- info: 'PqStealth.Erc8441.combineInput_1024_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.combineInput_1024_size

/-- info: 'PqStealth.Erc8441.mlkem1024_tHat_encoded_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.mlkem1024_tHat_encoded_size

/-- info: 'PqStealth.Erc8441.mlkem1024_u_encoded_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.mlkem1024_u_encoded_size

/-- info: 'PqStealth.Erc8441.mlkem1024_v_encoded_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.mlkem1024_v_encoded_size

/-- info: 'PqStealth.Erc8441.mlkem1024KEM_keygen_support_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.mlkem1024KEM_keygen_support_wf

/-- info: 'PqStealth.Erc8441.mlkem1024KEM_encaps_support_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.mlkem1024KEM_encaps_support_wf

/-- info: 'PqStealth.Erc8441.mlkem1024EkPacker_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.mlkem1024EkPacker_injOn

/-- info: 'PqStealth.Erc8441.mlkem1024CtPacker_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.mlkem1024CtPacker_injOn

/-- info: 'PqStealth.Erc8441.combinerPackers1024_injOn_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.combinerPackers1024_injOn_witness

/-- info: 'PqStealth.Erc8441.typedHybridCombine1024_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.typedHybridCombine1024_bytes

/-- info: 'PqStealth.Erc8441.secpMlkem1024Combine_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secpMlkem1024Combine_bytes

/-- info: 'PqStealth.Erc8441.secpMlkem1024_anonAdvantage_le_spr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secpMlkem1024_anonAdvantage_le_spr

/-- info: 'PqStealth.Erc8441.secpMlkem1024_announcement_unlinkAdvantage_le_indCpa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Erc8441.secpMlkem1024_announcement_unlinkAdvantage_le_indCpa

/-- info: 'PqStealth.Scheme3ROSecurityJoin.announcement_unlinkAdvantage_le_indCpa_1024' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROSecurityJoin.announcement_unlinkAdvantage_le_indCpa_1024

/-- info: 'PqStealth.Scheme3ROByteJoin.byteAnnouncement_eq_fullTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROByteJoin.byteAnnouncement_eq_fullTuple

/-- info: 'PqStealth.Scheme3ROByteJoin.byteAnnouncement_eq_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROByteJoin.byteAnnouncement_eq_real

/-- info: 'PqStealth.Scheme3ROByteJoin.byteAnnouncement_eq_oracleAnnouncement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROByteJoin.byteAnnouncement_eq_oracleAnnouncement

/-- info: 'PqStealth.Scheme3ROByteJoin.byteAnnouncement_real_ideal_le_1024' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROByteJoin.byteAnnouncement_real_ideal_le_1024

/-- info: 'PqStealth.Scheme3ROSecurity.guardedExperiment_real_ideal_le_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROSecurity.guardedExperiment_real_ideal_le_min

/-- info: 'PqStealth.Scheme3ROByteJoin.guardedByteAnnouncement_real_ideal_le_1024' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.Scheme3ROByteJoin.guardedByteAnnouncement_real_ideal_le_1024
