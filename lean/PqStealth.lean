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
import PqStealth.Erc8441Concrete
import PqStealth.KEMProfile
import PqStealth.Crypto.KAT
import PqStealth.UnintendedKey
import PqStealth.UnintendedKeyMLKEM
import PqStealth.CCAHybridSim
import PqStealth.CCAHybridReal
import PqStealth.CombinerCollision
import PqStealth.Erc8441VectorReplay
import PqStealth.Erc8441VectorExtras
import PqStealth.Erc8441EnvelopeReplay
import PqStealth.Erc8441AddressReplay
import PqStealth.Erc8441SeedReplay
import PqStealth.Erc8441SeedValidationReplay
import PqStealth.Erc8441MetaValidationReplay
import PqStealth.Erc8441MLKEMValidationReplay
import PqStealth.Erc8441MLKEMReplay
import PqStealth.Erc8441ScannerReplay
import PqStealth.Secp256k1Codec
import PqStealth.SecpHybridCombineLink
import PqStealth.Axioms

/-! # PqStealth: machine-checked KEM anonymity core for the ERC-8441 hybrid

Importing this module brings in the whole development and, via
`PqStealth.Axioms`, runs the axiom audit as part of the build. The development
includes the Scheme 3 / ML-KEM-1024 reference profile (PR #25), historical
ML-KEM-768 results including its reduction to MLWE, and generic KEM and
random-oracle game layers. The supported byte-game results use an abstract
byte-typed ECDH KEM; they do not establish concrete secp256k1 byte transport.
Design essays: `docs/`.
-/
