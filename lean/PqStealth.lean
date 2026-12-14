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
import PqStealth.WidenedSigning
import PqStealth.BlindingROM
import PqStealth.BlindingEntropy
import PqStealth.SharedSecretHiding
import PqStealth.AnonymityFromSPR
import PqStealth.MLKEM
import PqStealth.SPRTwoHop
import PqStealth.ClosedUnlinkability
import PqStealth.HybridMLKEM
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
import PqStealth.KEMProfile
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
`KEMProfile`, `HybridMLKEM`, `Crypto.KAT`); the classical comparison and
controls (`DKSAP`, `DKSAPOracle`, `Controls`, `Demo`).

`KEMProfile` is the KEM-generic security layer: `indCcaAssumed`,
`anoCcaAssumed`, the `StealthProfile` bundle, and the profile-parametric
unlinkability and completeness theorems. A new KEM (Frodo/LWE, NewHope/RLWE, a hybrid)
is instantiated by supplying the two bounds, not by re-proving the chain.

Two modules are reachable but not imported directly: `Advantage` (via `Games`
and `ROMUpToBad`) and the leaves `Crypto.Keccak` / `Crypto.Sha256` (via
`Crypto.KAT`). Every module under this directory is reachable from here.

Reading order: `Demo` → `DKSAP` → `ROMUpToBad` → `DKSAPOracle` → `Blinding` →
`Games` → `MultiUnlink` → `MultiRecipient` → `KEMAnonymity` → `HybridKEM` →
`Scheme3` → `ConstructionA` → `WidenedSigning` → `BlindingROM` →
`BlindingEntropy` → `SharedSecretHiding` → `AnonymityFromSPR` → `MLKEM` →
`SPRTwoHop` → `ClosedUnlinkability` → `Ownership` → `SpendSecurity` → `ConstructionASecurity` →
`Soundness` → `Controls`. Map: `README.md`; design essays: `docs/`.
`PqStealth.Axioms`, runs the axiom audit as part of the build.

Two layers plus the classical comparison. The algebraic core (`Blinding`,
`Invariants`, `Advantage`); the game layer (`Games`, `Reorder`, `MultiUnlink`,
`MultiRecipient`, `KEMAnonymity`, `HybridKEM`, `HybridRO`, `ConstructionA`,
`WidenedSigning`, `ROMUpToBad`, `BlindingROM`, `BlindingEntropy`,
`SharedSecretHiding`, `AnonymityFromSPR`, `MLKEM`, `SPRTwoHop`, `Ownership`,
`SpendSecurity`, `ConstructionASecurity`, `Soundness`, `KEMProfile`); the
classical comparison and controls (`DKSAP`, `DKSAPOracle`, `Controls`, `Demo`).

`KEMProfile` is the KEM-generic security layer: `indCcaAssumed`,
`anoCcaAssumed`, the `StealthProfile` bundle, and the profile-parametric
unlinkability and completeness theorems. A new KEM (Frodo/LWE, NewHope/RLWE, a
hybrid) is instantiated by supplying the two bounds, not by re-proving the
chain. `HybridKEM` proves the parallel-hybrid anonymity results
(`anonAdvantage_parallel_le_of_freeRider₁`, `anonAdvantage_parallel_le_sum_uncond`,
`anonAdvantage_eq_zero_of_freeRider`) and carries the `CiphertextFreeRider`
predicate with its non-vacuity witness and negative control. `HybridMLKEM`
composes the free-rider hybrid bound with the ML-KEM-768 SPR-to-MLWE reduction
(`anonAdvantage_parallel_mlkem768_le_mlwe`): a hybrid's ANO-CPA advantage down to
named MLWE terms, with no ε.

Two modules are reachable but not imported directly: `Advantage` (via `Games`
and `ROMUpToBad`). Every module under this directory is reachable from here.

Reading order: `Demo` → `DKSAP` → `ROMUpToBad` → `DKSAPOracle` → `Blinding` →
`Games` → `MultiUnlink` → `MultiRecipient` → `KEMAnonymity` → `HybridKEM` →
`ConstructionA` → `WidenedSigning` → `BlindingROM` → `BlindingEntropy` →
`SharedSecretHiding` → `AnonymityFromSPR` → `MLKEM` → `SPRTwoHop` → `HybridMLKEM` → `Ownership`
→ `SpendSecurity` → `ConstructionASecurity` → `Soundness` → `Controls`.
Map: `README.md`; design essays: `docs/`.
-/
