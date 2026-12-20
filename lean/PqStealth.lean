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
import PqStealth.Erc8441MetaValidationReplay
import PqStealth.Erc8441MLKEMValidationReplay
import PqStealth.Secp256k1Codec
import PqStealth.SecpHybridCombineLink
import PqStealth.Axioms

/-! # PqStealth: machine-checked KEM anonymity core for the ERC-8441 hybrid

Importing this module brings in the whole development and, via
`PqStealth.Axioms`, runs the axiom audit as part of the build. The modules are the
algebraic core (`Blinding`, `Invariants`), the game layer (`Games`, `Reorder`,
`KEMAnonymity`, `SharedSecretHiding`, `AnonymityFromSPR`), the ML-KEM-768
reduction to MLWE (`MLKEM`, `SPRTwoHop`) and the generic KEM layer with the
parallel hybrid (`HybridKEM`, `KEMProfile`, `HybridMLKEM`), plus `HybridRO`, the same hybrid with its combiner as a random oracle. Design essays:
`docs/`.
-/
