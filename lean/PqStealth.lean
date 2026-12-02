import PqStealth.Blinding
import PqStealth.Invariants
import PqStealth.Games
import PqStealth.KEMAnonymity
import PqStealth.HybridKEM
import PqStealth.Scheme3
import PqStealth.ANOAssumption
import PqStealth.Scheme3Wire
import PqStealth.MultiUnlink
import PqStealth.MultiRecipient
import PqStealth.ConstructionA
import PqStealth.WidenedSigning
import PqStealth.BlindingROM
import PqStealth.BlindingEntropy
import PqStealth.SharedSecretHiding
import PqStealth.AnonymityFromSPR
import PqStealth.MLKEM
import PqStealth.SPRTwoHop
import PqStealth.ClosedUnlinkability
import PqStealth.Ownership
import PqStealth.SpendSecurity
import PqStealth.ConstructionASecurity
import PqStealth.DKSAP
import PqStealth.DKSAPOracle
import PqStealth.ROMUpToBad
import PqStealth.Reorder
import PqStealth.Soundness
import PqStealth.Demo
import PqStealth.Controls
import PqStealth.Erc8441Concrete
import PqStealth.Crypto.KAT
import PqStealth.Axioms

/-! # PqStealth — machine-checked core for post-quantum stealth addresses

Importing this module brings in the whole development and, via
`PqStealth.Axioms`, runs the axiom audit as part of the build. Thirty-four
content modules in three layers: the algebraic core (`Blinding`, `Invariants`,
`Advantage`); the game layer (`Games`, `Reorder`, `MultiUnlink`,
`MultiRecipient`, `KEMAnonymity`, `HybridKEM`, `Scheme3`, `Scheme3Wire`,
`ConstructionA`, `WidenedSigning`, `ROMUpToBad`, `BlindingROM`,
`BlindingEntropy`, `SharedSecretHiding`, `AnonymityFromSPR`, `MLKEM`,
`ANOAssumption`, `SPRTwoHop`, `ClosedUnlinkability`, `Ownership`,
`SpendSecurity`, `ConstructionASecurity`, `Soundness`, `Erc8441Concrete`,
`Crypto.KAT`); the classical comparison and controls (`DKSAP`, `DKSAPOracle`,
`Controls`, `Demo`).

Two modules are reachable but not imported directly: `Advantage` (via `Games`
and `ROMUpToBad`) and the leaves `Crypto.Keccak` / `Crypto.Sha256` (via
`Crypto.KAT`). Every module under this directory is reachable from here.

Reading order: `Demo` → `DKSAP` → `ROMUpToBad` → `DKSAPOracle` → `Blinding` →
`Games` → `MultiUnlink` → `MultiRecipient` → `KEMAnonymity` → `HybridKEM` →
`Scheme3` → `ConstructionA` → `WidenedSigning` → `BlindingROM` →
`BlindingEntropy` → `SharedSecretHiding` → `AnonymityFromSPR` → `MLKEM` →
`SPRTwoHop` → `ClosedUnlinkability` → `Ownership` → `SpendSecurity` → `ConstructionASecurity` →
`Soundness` → `Controls`. Map: `README.md`; design essays: `docs/`.
-/
