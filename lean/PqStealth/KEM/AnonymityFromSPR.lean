import PqStealth.KEM.KEMAnonymity.Basic
import PqStealth.KEM.KEMAnonymity.StealthScheme

/-!
# KEM anonymity from ciphertext pseudorandomness

Proved: anonymity is bounded by the two per-branch SPR advantages -- hop through
a game whose challenge ciphertext comes from a key-independent simulator, hence
carries no information about the hidden bit -- and, chaining into
`unlinkAdvantage_ofKEMFull_le`, the full decomposition of stealth unlinkability
into five named advantages with no unnamed slack.

Assumed: the SPR terms are decomposed in `SPRTwoHop` into three MLWE hops
(keyHopAdv, ctHopAdv, keyRestorationAdv) plus two named residual terms
(primitive idealization, key-generation idealization); the encoding term
vanishes by the compressed-uniform simulator. The ANO-CCA layer
(`KEM.ANO_CCA_Advantage_le_of_spr_full`; `SPRCCA` for the SPR-CCA form) states the same
two-hop bound for a decapsulation-querying adversary — Xagawa, ePrint 2021/1323, Theorem 2.5.
Bounding the CCA-context terms at ML-KEM-768 is open. See `docs/proofs/spr-two-hop.md`.

## Main definitions

* `PqStealth.KEM.sprAdv`: SPR advantage on branch `b`, a real encapsulation to key `b` against a
  simulated ciphertext

## Main statements

* `PqStealth.KEM.anonAdvantage_le_sprAdv`: anonymity is bounded by the two per-branch SPR
  advantages, by hopping through the simulated game

## References

* [Xag22]: Theorem 2.5 (SPR-CCA implies ANON-CCA), the ANO-CCA layer's two-hop bound
-/

open OracleComp OracleSpec

namespace PqStealth

variable {PK SK C K : Type}

namespace KEM

/-! ## The simulated branch and per-branch SPR advantages

`sim` is a key-independent ciphertext simulator; for ML-KEM, uniform bytes. -/

/-- The anonymity experiment's branch with a simulated (key-independent)
challenge ciphertext. -/
def simBranch (sim : ProbComp C) (adv : StealthScheme.UnlinkAdv PK C)
    (a : PK × PK) : ProbComp Bool := do
  let c ← sim
  adv a.1 a.2 c

/-- SPR advantage on branch `b`: distinguishing a real encapsulation to key `b`
from a simulated ciphertext, in the full anonymity context. For ML-KEM-768 it
is decomposed by `mlkem768_sprAdv_le_two_hop_decomposition` (`SPRTwoHop`). -/
noncomputable def sprAdv (kem : KEM PK SK C K) (sim : ProbComp C)
    (adv : StealthScheme.UnlinkAdv PK C) (b : Bool) : ℝ :=
  (kem.anonSetup >>= kem.anonBranch adv b).boolDistAdvantage
    (kem.anonSetup >>= simBranch sim adv)

/-- **The structured open arrow.** Anonymity is bounded by the two per-branch SPR
advantages, by hopping through the simulated game. All that then separates
ML-KEM anonymity from MLWE is the SPR-of-K-PKE step. -/
theorem anonAdvantage_le_sprAdv (kem : KEM PK SK C K) (sim : ProbComp C)
    (adv : StealthScheme.UnlinkAdv PK C) :
    kem.anonAdvantage adv ≤ kem.sprAdv sim adv true + kem.sprAdv sim adv false := by
  rw [KEM.anonAdvantage_eq_branchDistAdvantage, KEM.sprAdv, KEM.sprAdv,
    ProbComp.boolDistAdvantage_comm (kem.anonSetup >>= kem.anonBranch adv false)]
  exact ProbComp.boolDistAdvantage_triangle _ _ _

end KEM

/-! ## Capstone: the full unlinkability decomposition -/

variable {Aux : Type} [DecidableEq Aux] [SampleableType K]

/-- **Full-chain unlinkability bound.** The complete announcement decomposes into
five named advantages with no unnamed slack: the whole reduction skeleton of the
scheme's privacy. -/
theorem unlinkAdvantage_ofKEMFull_le_full_decomposition
    (kem : KEM PK SK C K) (auxGen : K → PK → Aux) (sim : ProbComp C)
    (adv : StealthScheme.UnlinkAdv PK (C × Aux)) :
    (StealthScheme.ofKEMFull kem auxGen).unlinkAdvantage adv ≤
      sharedSecretHiding kem auxGen adv true
      + auxKeyIndependence kem auxGen adv
      + (kem.sprAdv sim (adv.cipherOf auxGen) true
         + kem.sprAdv sim (adv.cipherOf auxGen) false)
      + sharedSecretHiding kem auxGen adv false := by
  calc (StealthScheme.ofKEMFull kem auxGen).unlinkAdvantage adv
      ≤ sharedSecretHiding kem auxGen adv true
        + auxKeyIndependence kem auxGen adv
        + kem.anonAdvantage (adv.cipherOf auxGen)
        + sharedSecretHiding kem auxGen adv false :=
        unlinkAdvantage_ofKEMFull_le kem auxGen adv
    _ ≤ sharedSecretHiding kem auxGen adv true
        + auxKeyIndependence kem auxGen adv
        + (kem.sprAdv sim (adv.cipherOf auxGen) true
           + kem.sprAdv sim (adv.cipherOf auxGen) false)
        + sharedSecretHiding kem auxGen adv false := by
        gcongr
        exact kem.anonAdvantage_le_sprAdv sim (adv.cipherOf auxGen)

end PqStealth
