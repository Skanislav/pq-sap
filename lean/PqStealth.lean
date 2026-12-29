import PqStealth.Foundations.Blinding
import PqStealth.Foundations.ByteSplit
import PqStealth.Foundations.Invariants
import PqStealth.Foundations.Reorder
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
import PqStealth.KEM.TableOracle
import PqStealth.KEM.UnintendedKey
import PqStealth.KEM.UpstreamANO
import PqStealth.MLKEM.ClosedUnlinkability
import PqStealth.MLKEM.MLKEM
import PqStealth.MLKEM.SPRCCA
import PqStealth.MLKEM.SPRTwoHop.Assumptions
import PqStealth.MLKEM.SPRTwoHop.Decomposition
import PqStealth.MLKEM.SPRTwoHop.Hops
import PqStealth.MLKEM.SPRTwoHop.Instances
import PqStealth.MLKEM.UnintendedKeyMLKEM
import PqStealth.Hybrid.CCAHybridBound
import PqStealth.Hybrid.CCAHybridReal
import PqStealth.Hybrid.CCAHybridSim
import PqStealth.Hybrid.CCAHybridTable
import PqStealth.Hybrid.CCAHybridTableBound
import PqStealth.Hybrid.CombinerCollision
import PqStealth.Hybrid.DeltaCompleteness
import PqStealth.Hybrid.EcdhKEM
import PqStealth.Hybrid.HybridKEM.FreeRider
import PqStealth.Hybrid.HybridKEM.FreeRiderCondition
import PqStealth.Hybrid.HybridKEM.Marginals
import PqStealth.Hybrid.HybridKEM.Parallel
import PqStealth.Hybrid.HybridKEM.SumBound
import PqStealth.Hybrid.HybridMLKEM
import PqStealth.Hybrid.HybridRO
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
import PqStealth.Erc8441.AddressBlinding
import PqStealth.Erc8441.CCAHybridMLKEM1024
import PqStealth.Erc8441.Erc8441Concrete
import PqStealth.Erc8441.Erc8441Sec2Closed
import PqStealth.Erc8441.Erc8441VectorReplay
import PqStealth.Erc8441.Erc8441WireVectors
import PqStealth.Erc8441.ErcModelAgreement
import PqStealth.Erc8441.ErcModelCurve
import PqStealth.Erc8441.ErcModelEkCheck
import PqStealth.Erc8441.ErcModelMetaAddress
import PqStealth.Erc8441.ErcModelMethods
import PqStealth.Erc8441.ErcModelScan
import PqStealth.Erc8441.ErcModelSender
import PqStealth.Erc8441.HybridCombineInj
import PqStealth.Erc8441.HybridCombineLink
import PqStealth.Erc8441.MLKEM1024ReferenceChecks
import PqStealth.Erc8441.OffsetDigest
import PqStealth.Erc8441.OffsetRetry
import PqStealth.Erc8441.OffsetSampler
import PqStealth.Erc8441.ScannerErc
import PqStealth.Erc8441.ScannerTiming
import PqStealth.Erc8441.Scheme3Bytes
import PqStealth.Erc8441.Scheme3BytesGame
import PqStealth.Erc8441.Scheme3ROM
import PqStealth.Erc8441.Scheme3ROMDetection
import PqStealth.Erc8441.Scheme3Secp256k1Concrete
import PqStealth.Erc8441.Secp256k1Codec
import PqStealth.Erc8441.Secp256k1CodecVectors
import PqStealth.Erc8441.Secp256k1KEM
import PqStealth.Erc8441.Secp256k1KeyCollision
import PqStealth.Erc8441.Secp256k1ScalarMul
import PqStealth.Erc8441.Secp256k1Sec2
import PqStealth.Crypto.KAT
import PqStealth.Erc8441.Erc8441Methods
import PqStealth.Erc8441.Scheme3ROMUnlink
import PqStealth.Axioms

/-! # PqStealth: active SchemeId 3 ML-KEM-1024 target

The repository targets ERC-8441 as updated in ethereum/ERCs `c5fab622`
(2026-12-22), which binds explicit schemeId 3 to ML-KEM-1024; this target does
not claim wire conformance or deployed behavior. The separately named legacy 768 reductions and vectors are
not the active binding. The 1024 statements preserve their conditional
assumptions and do not establish concrete KEM security or correctness bounds.
Importing this module runs the axiom audit in `PqStealth.Axioms`.
-/
