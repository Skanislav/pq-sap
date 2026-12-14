import PqStealth.Blinding
import PqStealth.Invariants
import PqStealth.Games
import PqStealth.KEMAnonymity
import PqStealth.HybridKEM
import PqStealth.Scheme3
import PqStealth.ANOAssumption
import PqStealth.Scheme3Wire

import PqStealth.HybridRO
import PqStealth.MultiUnlink
import PqStealth.MultiRecipient
import PqStealth.ConstructionA
import PqStealth.BlindingROM
import PqStealth.SharedSecretHiding
import PqStealth.AnonymityFromSPR
import PqStealth.MLKEM
import PqStealth.SPRTwoHop
import PqStealth.ClosedUnlinkability
import PqStealth.HybridMLKEM
import PqStealth.Ownership
import PqStealth.DKSAP
import PqStealth.DKSAPOracle
import PqStealth.ROMUpToBad
import PqStealth.Reorder
import PqStealth.Soundness
import PqStealth.Demo
import PqStealth.Controls
import PqStealth.WidenedSigning
import PqStealth.BlindingEntropy
import PqStealth.SpendSecurity
import PqStealth.ConstructionASecurity
import PqStealth.KEMProfile
import PqStealth.Erc8441Concrete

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

/-- info: 'PqStealth.CRYPTREC_ANOCCA_Bundle.toAssumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.CRYPTREC_ANOCCA_Bundle.toAssumed

/-- info: 'PqStealth.scheme3ParallelHybrid768' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3ParallelHybrid768

/-- info: 'PqStealth.hybrid768AnonAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.hybrid768AnonAdvantage


/-! ## ERC-8441 scheme-3 abstract model (`Scheme3`) -/

/-- info: 'PqStealth.scheme3_perfectlyComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3_perfectlyComplete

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

/-- info: 'PqStealth.scheme3HybridKEM_perfectlyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3HybridKEM_perfectlyCorrect

/-- info: 'PqStealth.scheme3HybridKEMOfComponents_perfectlyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.scheme3HybridKEMOfComponents_perfectlyCorrect

/-- info: 'PqStealth.unlinkAdvantage_ofKEMFull_le_full_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.unlinkAdvantage_ofKEMFull_le_full_decomposition

/-! ## Spend side (`Ownership`) -/

/-- info: 'PqStealth.honest_witness_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.honest_witness_valid

/-! ## DKSAP: completeness and the quantum key-recovery attack (`DKSAP`) -/

/-- info: 'PqStealth.dksap_derivation_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksap_derivation_agrees

/-- info: 'PqStealth.dksap_perfectlyComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksap_perfectlyComplete

/-- info: 'PqStealth.dksap_recover_eq_honest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksap_recover_eq_honest

/-- info: 'PqStealth.dksap_key_recovery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksap_key_recovery

/-! ## DKSAP under a classical adversary (`DKSAP`) -/

/-- info: 'PqStealth.dksapIdeal_unlinkAdvantage_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksapIdeal_unlinkAdvantage_eq_zero

/-- info: 'PqStealth.dksap_unlinkAdvantage_le_hashedDH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksap_unlinkAdvantage_le_hashedDH

/-- info: 'PqStealth.hashedDH_le_ddh_add_es' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.hashedDH_le_ddh_add_es

/-- info: 'PqStealth.dksap_unlinkAdvantage_le_ddh_add_es' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksap_unlinkAdvantage_le_ddh_add_es

/-- info: 'PqStealth.evalDist_pull₆' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.evalDist_pull₆

/-! ## DKSAP with a discrete-log oracle (`DKSAPOracle`) -/

/-- info: 'PqStealth.dlogAttack_isTotalQueryBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dlogAttack_isTotalQueryBound

/-- info: 'PqStealth.dlogAttack_not_isTotalQueryBound_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dlogAttack_not_isTotalQueryBound_one

/-- info: 'PqStealth.dksapAnnounce_mem_announce_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksapAnnounce_mem_announce_support

/-- info: 'PqStealth.dlogAttack_key_recovery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dlogAttack_key_recovery

/-- info: 'PqStealth.dlogAttack_forall_key_recovery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dlogAttack_forall_key_recovery

/-! ## DKSAP in the random-oracle model (`DKSAPOracle`) -/

/-- info: 'PqStealth.dksapROIdeal_boolDistAdvantage_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksapROIdeal_boolDistAdvantage_eq_zero

/-- info: 'PqStealth.dksap_unlinkAdvantageRO_le_hashedDHRO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksap_unlinkAdvantageRO_le_hashedDHRO

/-- info: 'PqStealth.dksapRORun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksapRORun_eq

/-- info: 'PqStealth.hashedDHRO_le_dksapROBadProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.hashedDHRO_le_dksapROBadProb

/-- info: 'PqStealth.dksap_unlinkAdvantageRO_le_badProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksap_unlinkAdvantageRO_le_badProb

/-! ## Identical until bad for the lazy random oracle (`ROMUpToBad`) -/

/-- info: 'PqStealth.measureETVDist_programmedROImpl_trackingROImpl_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.measureETVDist_programmedROImpl_trackingROImpl_le

/-- info: 'PqStealth.measureTVDist_run'_roImpl_cacheOr_le_probEvent_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.measureTVDist_run'_roImpl_cacheOr_le_probEvent_bad

/-- info: 'PqStealth.probEvent_flag_programmed_eq_tracking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.probEvent_flag_programmed_eq_tracking

/-- info: 'PqStealth.measureTVDist_run'_cacheQuery_run'_empty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.measureTVDist_run'_cacheQuery_run'_empty_le

/-! ## Negative control (`Controls`) -/

/-- info: 'PqStealth.dksapBroken_not_perfectlyComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksapBroken_not_perfectlyComplete

/-! ## Honest signing keys (`Invariants`) -/

/-- info: 'PqStealth.blinded_is_signing_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.blinded_is_signing_key

/-! ## Detection completeness of the KEM-based scheme (`KEMAnonymity`) -/

/-- info: 'PqStealth.perfectlyComplete_ofKEMFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.perfectlyComplete_ofKEMFull

/-! ## Construction A inside the game model (`ConstructionA`) -/

/-- info: 'PqStealth.auxKeyIndependence_eq_zero_of_pk_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.auxKeyIndependence_eq_zero_of_pk_independent

/-- info: 'PqStealth.auxKeyIndependence_tagOnly_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.auxKeyIndependence_tagOnly_eq_zero

/-- info: 'PqStealth.ConstructionA.stealthAddr_eq_blinded_pk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.stealthAddr_eq_blinded_pk

/-- info: 'PqStealth.ConstructionA.announced_key_isOwnershipWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.announced_key_isOwnershipWitness

/-- info: 'PqStealth.ConstructionA.unlinkAdvantage_metaKem_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.unlinkAdvantage_metaKem_le
/-- info: 'PqStealth.ConstructionA.blindExpandIdealizationBound_zero_of_expandIsIdeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.blindExpandIdealizationBound_zero_of_expandIsIdeal

/-- info: 'PqStealth.ConstructionA.idealAux_indep_of_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.idealAux_indep_of_t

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

/-! ## Spend forgery as matrix-SIS (`Ownership`) -/

/-- info: 'PqStealth.spendForgeryAdvantage_eq_sis_advantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.spendForgeryAdvantage_eq_sis_advantage

/-- info: 'PqStealth.spendForgeryAdvantage_le_augmentedSIS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.spendForgeryAdvantage_le_augmentedSIS

/-- info: 'PqStealth.mldsa_spendForgeryAdvantage_eq_sis_advantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mldsa_spendForgeryAdvantage_eq_sis_advantage

/-- info: 'PqStealth.augmentedSISProblem_isValid_eq_matrixProblem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.augmentedSISProblem_isValid_eq_matrixProblem

/-- info: 'PqStealth.spendForgeryAdvantage_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.spendForgeryAdvantage_ne_top

/-- info: 'PqStealth.augmentedWitness_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.augmentedWitness_ne_zero

/-- info: 'PqStealth.honest_augmented_witness_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.honest_augmented_witness_valid

/-- info: 'PqStealth.ownershipValid_mldsaShort_iff_isSigningKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ownershipValid_mldsaShort_iff_isSigningKey

/-! ## Game-layer controls (`Controls`) -/

/-- info: 'PqStealth.unlinkAdvantage_leakyAdv_eq_one_sub_keyCollisionProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.unlinkAdvantage_leakyAdv_eq_one_sub_keyCollisionProb

/-- info: 'PqStealth.leakyKEM_anonAdvantage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.leakyKEM_anonAdvantage_eq

/-- info: 'PqStealth.deadKEM_ofKEMFull_not_perfectlyComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.deadKEM_ofKEMFull_not_perfectlyComplete

/-- info: 'PqStealth.perfectlyComplete_ofKEMFullNoTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.perfectlyComplete_ofKEMFullNoTag

/-- info: 'PqStealth.probOutput_falsePositiveExp_ofKEMFullNoTag_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.probOutput_falsePositiveExp_ofKEMFullNoTag_eq_one

/-! ## Multi-challenge unlinkability (`MultiUnlink`) -/

/-- info: 'PqStealth.StealthScheme.unlinkAdvantageMulti_eq_branchDistAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.unlinkAdvantageMulti_eq_branchDistAdvantage

/-- info: 'PqStealth.ProbComp.boolDistAdvantage_le_sum_hybrids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ProbComp.boolDistAdvantage_le_sum_hybrids

/-- info: 'PqStealth.StealthScheme.evalDist_announceList_append_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.evalDist_announceList_append_cons

/-- info: 'PqStealth.StealthScheme.unlinkAdvantage_hybridAdv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.unlinkAdvantage_hybridAdv_eq

/-- info: 'PqStealth.StealthScheme.unlinkAdvantageMulti_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.unlinkAdvantageMulti_le_sum

/-- info: 'PqStealth.StealthScheme.unlinkAdvantageMulti_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.unlinkAdvantageMulti_le_mul

/-- info: 'PqStealth.StealthScheme.unlinkAdvantageMulti_ofKEMFull_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.unlinkAdvantageMulti_ofKEMFull_le_sum

/-- info: 'PqStealth.StealthScheme.unlinkAdvantageMulti_ofKEMFull_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.unlinkAdvantageMulti_ofKEMFull_le

/-! ## Detection soundness (`Soundness`) -/

/-- info: 'PqStealth.card_fiber_eval'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.card_fiber_eval'

/-- info: 'PqStealth.probOutput_map_get_uniformSample_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.probOutput_map_get_uniformSample_vector

/-- info: 'PqStealth.dksap_falsePositiveRate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksap_falsePositiveRate_eq

/-- info: 'PqStealth.dksap_falsePositiveRate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.dksap_falsePositiveRate_le

/-- info: 'PqStealth.falsePositiveRate_ofKEMFull_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.falsePositiveRate_ofKEMFull_le

/-- info: 'PqStealth.decapsRoR_eq_zero_of_decaps_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.decapsRoR_eq_zero_of_decaps_uniform

/-- info: 'PqStealth.falsePositiveRate_ofKEMFull_le_of_decaps_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.falsePositiveRate_ofKEMFull_le_of_decaps_uniform

/-- info: 'PqStealth.auxCollisionFree_taggedAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.auxCollisionFree_taggedAux

/-- info: 'PqStealth.soundWithin_ofKEMFull_taggedAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.soundWithin_ofKEMFull_taggedAux

/-- info: 'PqStealth.soundWithin_ofKEMFull_oneByteTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.soundWithin_ofKEMFull_oneByteTag

/-- info: 'PqStealth.soundWithin_ofKEMFull_byteTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.soundWithin_ofKEMFull_byteTag

/-- info: 'PqStealth.falsePositiveRate_ofKEMFullNoTag_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.falsePositiveRate_ofKEMFullNoTag_eq_one

/-! ## `n`-recipient unlinkability (`MultiRecipient`) -/

/-- info: 'PqStealth.StealthScheme.evalDist_pubKeysN_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.evalDist_pubKeysN_update

/-- info: 'PqStealth.StealthScheme.evalDist_pubKeysN_embedPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.evalDist_pubKeysN_embedPair

/-- info: 'PqStealth.StealthScheme.unlinkAdvantageN_eq_branchDistAdvantage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.unlinkAdvantageN_eq_branchDistAdvantage

/-- info: 'PqStealth.StealthScheme.evalDist_unlinkBranch_pairGuessAdv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.evalDist_unlinkBranch_pairGuessAdv

/-- info: 'PqStealth.StealthScheme.sum_probOutput_unlinkBranchNAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.sum_probOutput_unlinkBranchNAt

/-- info: 'PqStealth.StealthScheme.unlinkAdvantageN_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.unlinkAdvantageN_le_sum

/-- info: 'PqStealth.StealthScheme.unlinkAdvantageN_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.unlinkAdvantageN_le_mul

/-- info: 'PqStealth.StealthScheme.unlinkAdvantageN_ofKEMFull_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.StealthScheme.unlinkAdvantageN_ofKEMFull_le

/-! ## The address hash as a random oracle (`BlindingROM`) -/

/-- info: 'PqStealth.ConstructionA.simulateQ_romImpl_liftComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.simulateQ_romImpl_liftComp

/-- info: 'PqStealth.ConstructionA.run_hashAddrRO_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.run_hashAddrRO_empty

/-- info: 'PqStealth.ConstructionA.blindGameRO_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.blindGameRO_eq

/-- info: 'PqStealth.ConstructionA.blindingAdvantageRO_eq_zero_of_no_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.blindingAdvantageRO_eq_zero_of_no_query

/-- info: 'PqStealth.ConstructionA.blindingAdvantageRO_le_blindBadProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.blindingAdvantageRO_le_blindBadProb

/-! ## The ROM query bound (`ROMUpToBad` query budget, `BlindingEntropy`) -/

/-- info: 'PqStealth.probEvent_bind_le_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.probEvent_bind_le_const

/-- info: 'PqStealth.probEvent_flag_trackingROImpl_pointPolicy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.probEvent_flag_trackingROImpl_pointPolicy_le

/-- info: 'PqStealth.roImpl_run_keys_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.roImpl_run_keys_subset

/-- info: 'PqStealth.probEvent_isSome_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.probEvent_isSome_apply_le

/-- info: 'PqStealth.ConstructionA.probOutput_blindBadQuery_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.probOutput_blindBadQuery_le

/-- info: 'PqStealth.ConstructionA.blindBadProb_le_queryBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.blindBadProb_le_queryBound

/-- info: 'PqStealth.ConstructionA.blindingAdvantageRO_le_queryBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.blindingAdvantageRO_le_queryBound

/-! ## The ML-DSA address-point mass (`BlindingEntropy`) -/

/-- info: 'PqStealth.ConstructionA.power2RoundCoeff_decomp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.power2RoundCoeff_decomp

/-- info: 'PqStealth.ConstructionA.power2RoundCoeff_low_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.power2RoundCoeff_low_range

/-- info: 'PqStealth.ConstructionA.card_power2Round_fiber_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.card_power2Round_fiber_le

/-- info: 'PqStealth.ConstructionA.blindPointMassBound_mldsa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.blindPointMassBound_mldsa

/-- info: 'PqStealth.ConstructionA.blindPointMassBound_mldsa65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.blindPointMassBound_mldsa65

/-! ## Widened ML-DSA signing for blinded keys (`WidenedSigning`) -/

/-- info: 'MLDSA.sampleInBall_smul_widened_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MLDSA.sampleInBall_smul_widened_bound

/-- info: 'MLDSA.widenedValidKeyPair_blinded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MLDSA.widenedValidKeyPair_blinded

/-- info: 'MLDSA.wApprox_eq_of_keyIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MLDSA.wApprox_eq_of_keyIdentity

/-- info: 'MLDSA.cube_shift_accept_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MLDSA.cube_shift_accept_prob

/-- info: 'MLDSA.widened_z_accepted_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MLDSA.widened_z_accepted_independent

/-- info: 'MLDSA.mldsa65_widened_z_accept_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MLDSA.mldsa65_widened_z_accept_prob

/-- info: 'MLDSA.widened_ids_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MLDSA.widened_ids_complete

/-- info: 'MLDSA.widened_ids_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MLDSA.widened_ids_hvzk

/-! ## Related-key spend security (`SpendSecurity`, `ConstructionASecurity`) -/

/-- info: 'PqStealth.ConstructionA.unlinkAdvantage_full_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.unlinkAdvantage_full_bound

/-- info: 'PqStealth.ConstructionA.unlinkAdvantageMulti_full_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.unlinkAdvantageMulti_full_bound

/-- info: 'PqStealth.ownershipValid_subtractOffset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ownershipValid_subtractOffset

/-- info: 'PqStealth.relatedSpendAdvantage_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.relatedSpendAdvantage_le_sum

/-- info: 'PqStealth.relatedSpendAdvantage_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.relatedSpendAdvantage_le_mul

/-- info: 'PqStealth.relatedSpendAdvantageAt_le_spendForgery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.relatedSpendAdvantageAt_le_spendForgery

/-- info: 'PqStealth.relatedSpendAdvantage_le_mul_spendForgery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.relatedSpendAdvantage_le_mul_spendForgery

/-- info: 'PqStealth.cInfNorm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.cInfNorm_sub_le

/-- info: 'PqStealth.mldsaShort_subtractOffset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mldsaShort_subtractOffset

/-- info: 'PqStealth.mldsa_relatedSpendAdvantage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.mldsa_relatedSpendAdvantage_le

/-- info: 'PqStealth.CmaToNmaLossNN_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.CmaToNmaLossNN_val

/-- info: 'PqStealth.ConstructionA.relatedSpendAdvantage_le_mul_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.ConstructionA.relatedSpendAdvantage_le_mul_capstone


/-! ## KEM-generic security profiles (`KEMProfile`) -/

/-- info: 'PqStealth.KEM.unlinkAdvantage_le_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.unlinkAdvantage_le_of_profile

/-- info: 'PqStealth.KEM.perfectlyComplete_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.perfectlyComplete_of_profile

/-- info: 'PqStealth.KEM.StealthProfile.ofAssumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.StealthProfile.ofAssumed

/-- info: 'PqStealth.KEM.StealthProfile.epsilonANO_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.StealthProfile.epsilonANO_nonneg

/-! ## The CPA → CCA anonymity bridge (`KEMProfile`) -/

/-- info: 'PqStealth.KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO

/-- info: 'PqStealth.KEM.anonAdvantage_le_epsilonANO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.anonAdvantage_le_epsilonANO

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

/-- info: 'PqStealth.hybrid768_anonAdvantage_le_epsANO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.hybrid768_anonAdvantage_le_epsANO

/-- info: 'PqStealth.hybrid768_anonAdvantage_le_assumed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.hybrid768_anonAdvantage_le_assumed_zero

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

The genuinely un-auditable part is `Crypto/KAT`: its eight KAT theorems are
`native_decide` over SHA-256/SHA3-256 computations, which `decide` cannot reduce.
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

/-! ## Random-oracle combiner hybrid (`HybridRO`) -/

/-- info: 'PqStealth.KEM.parallelROWith_eq_parallel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.parallelROWith_eq_parallel

/-- info: 'PqStealth.KEM.parallelROWith_perfectlyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PqStealth.KEM.parallelROWith_perfectlyCorrect
