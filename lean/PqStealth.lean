import PqStealth.Blinding
import PqStealth.Invariants
import PqStealth.Games
import PqStealth.KEMAnonymity
import PqStealth.PaymentObservation
import PqStealth.UpstreamANO
import PqStealth.MatchOracle
import PqStealth.HybridKEM
import PqStealth.Scheme3
import PqStealth.Scheme3Observation
import PqStealth.Scheme5
import PqStealth.Scheme3ToScheme5Channel
import PqStealth.Scheme3Transport
import PqStealth.ANOAssumption
import PqStealth.Scheme3Wire
import PqStealth.EcdhKEM
import PqStealth.EcdhHybrid768
import PqStealth.HybridCombineInj
import PqStealth.Secp256k1KEM
import PqStealth.HybridCombineLink
import PqStealth.AddressBlinding
import PqStealth.OffsetRetry
import PqStealth.OffsetDigest
import PqStealth.Secp256k1Codec
import PqStealth.Secp256k1ScalarMul
import PqStealth.Scheme3Secp256k1Concrete
import PqStealth.HybridRO
import PqStealth.SharedSecretHiding
import PqStealth.AnonymityFromSPR
import PqStealth.MLKEM
import PqStealth.SPRTwoHop
import PqStealth.ClosedUnlinkability
import PqStealth.HybridMLKEM
import PqStealth.Reorder
import PqStealth.Erc8441Concrete
import PqStealth.KEMProfile
import PqStealth.Crypto.KAT
import PqStealth.UnintendedKey
import PqStealth.UnintendedKeyMLKEM
import PqStealth.CCAHybridSim
import PqStealth.CCAHybridReal
import PqStealth.CombinerCollision
import PqStealth.Erc8441VectorReplay
import PqStealth.Secp256k1CodecVectors
import PqStealth.SPRCCA
import PqStealth.ByteSplit
import PqStealth.DetectionSoundness
import PqStealth.DeltaCompleteness
import PqStealth.MLKEM1024ReferenceChecks
import PqStealth.Axioms

/-! # PqStealth: active SchemeId 3 ML-KEM-1024 target

The repository targets ERC-8441 as updated in ethereum/ERCs `c5fab622`
(2026-12-22), which binds explicit schemeId 3 to ML-KEM-1024; this target does
not claim wire conformance or deployed behavior. The separately named legacy 768 reductions and vectors are
not the active binding. The 1024 statements preserve their conditional
assumptions and do not establish concrete KEM security or correctness bounds.
Importing this module runs the axiom audit in `PqStealth.Axioms`.
-/
