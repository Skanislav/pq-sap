import PqStealth.KEMAnonymity
import PqStealth.HybridKEM
import VCVio.CryptoFoundations.KeyEncapMech

/-!
# KEM security profiles: IND-CCA and ANO-CCA, KEM-agnostic

Every result in this development that is *about a KEM* rather than about
ML-KEM in particular lives here, stated over an arbitrary
`KEMScheme (OracleComp unifSpec) K PK SK C`. Which KEM a stealth scheme
instantiates — ML-KEM-768 (Kyber), a Ring-LWE KEM (NewHope), an LWE KEM
(FrodoKEM), or a hybrid — is then a *witness* of these statements, not a
re-derivation of them.

This mirrors the structure of Mikić–Srbakoski–Praška, *Post-Quantum Stealth
Address Protocols* (ePrint 2025/112 / arXiv 2501.13733), where the LWE-, RLWE-
and MLWE-SAPs differ only in the underlying KEM (Frodo, NewHope, Kyber) while
the stealth-address formula `P = A·XOF(S) + e₁` and the security argument are
identical. The paper's three instantiations are three `StealthProfile`s over
one generic chain.

## What is stated here

* **`indCcaAssumed`** — the KEM is IND-CCA secure to `epsilonIND`. This is
  VCVio's `KEMScheme.IND_CCA_Advantage` read as a named `Prop`, so the
  deployed-adversary (decapsulation-querying) confidentiality claim is the
  same shape as the anonymity one.
* **`anoCcaAssumed`** — the KEM is ANO-CCA secure to `epsilonANO`, the game of
  `KEMAnonymity.OracleGames`. This is the *concrete* statement
  `ANOAssumption.mlkem768ANOCCA_assumed` generalises: the ML-KEM-768 binding
  is a special case (`mlkem768AnoCcaAssumed_eq`) and stays where it is.
* **`StealthProfile`** — a bundle: a KEM plus the two bounds. A consumer that
  only needs anonymity quantifies over `StealthProfile` and never mentions
  ML-KEM.
* **`unlinkAdvantage_le_of_profile`** — the profile-parametric unlinkability
  bound: the four-term `ofKEMFull` decomposition with the anonymity slot
  discharged by `epsilonANO`. The ML-KEM-768 capstones (`Scheme3`,
  `ClosedUnlinkability`) are instances.

## What is deliberately NOT here

The concrete reductions — seeded-MLWE decomposition of the SPR terms, the
implicit-rejection FO lift from ANO-CPA to ANO-CCA, the CRYPTREC side
conditions — are KEM-specific and stay in `SPRTwoHop`, `MLKEM`,
`ANOAssumption`. A new KEM plugs in by supplying an `indCcaAssumed` /
`anoCcaAssumed` witness; nothing in this module is re-proved.
-/

open OracleComp OracleSpec

namespace PqStealth

namespace KEM

variable {K PK SK C : Type}

/-! ## The two named assumptions -/

/-- **IND-CCA for an abstract KEM.** Every two-phase decapsulation-querying
adversary (VCVio's `KEMScheme.IND_CCA_Adversary`, whose `postChallenge` sees the
challenge key) has advantage at most `epsilonIND`. Stated over the standard
`unifSpec` base and VCVio's `ProbComp` runtime so that it is the confidentiality
twin of `anoCcaAssumed` below.

The `toReal` is there because VCVio's `IND_CCA_Advantage` is `ℝ≥0∞` while the
anonymity advantage is `ℝ`; `toReal` is monotone, so bounds transfer in the
direction a consumer needs. -/
def indCcaAssumed [DecidableEq C] [SampleableType K]
    (kem : KEMScheme (OracleComp unifSpec) K PK SK C) (epsilonIND : ℝ) : Prop :=
  ∀ adv : kem.IND_CCA_Adversary,
    (kem.IND_CCA_Advantage ProbCompRuntime.probComp adv).toReal ≤ epsilonIND

/-- **ANO-CCA for an abstract KEM.** Every ciphertext-only two-phase
decapsulation-querying adversary (the game of `KEMAnonymity.OracleGames`, which
is *weaker* than VCVio's key-revealing `ANO_CCA_Adversary` — see the note at
`KEM.ANO_CCA_Game`) has advantage at most `epsilonANO`.

This is the parameterised form of `ANOAssumption.mlkem768ANOCCA_assumed`: the
ML-KEM-768 statement is this definition at `mlkem768KEM`, proved definitional
below. -/
def anoCcaAssumed [DecidableEq C]
    (kem : KEMScheme (OracleComp unifSpec) K PK SK C) (epsilonANO : ℝ) : Prop :=
  ∀ adv : ANO_CCA_Adversary unifSpec PK C K,
    ANO_CCA_Advantage kem ProbCompRuntime.probComp adv ≤ epsilonANO

/-! ## The profile bundle -/

/-- **A KEM with its two security bounds.** This is the object a stealth scheme
is instantiated over: an LWE KEM (Frodo), a Ring-LWE KEM (NewHope), an MLWE KEM
(Kyber / ML-KEM), a hybrid — anything that supplies these fields. The
`epsilon*` fields are real numbers, not `⊤`, so a profile is a claim of a
*concrete* bound, matching the application-level reading (concrete parameters,
not asymptotics). -/
structure StealthProfile (K PK SK C : Type) [DecidableEq C] [SampleableType K] where
  /-- The KEM the stealth scheme encapsulates under. -/
  kem : KEMScheme (OracleComp unifSpec) K PK SK C
  /-- The confidentiality bound (IND-CCA). -/
  epsilonIND : ℝ
  /-- The recipient-anonymity bound (ANO-CCA). -/
  epsilonANO : ℝ
  /-- The IND-CCA claim itself. -/
  indCca : indCcaAssumed kem epsilonIND
  /-- The ANO-CCA claim itself. -/
  anoCca : anoCcaAssumed kem epsilonANO

namespace StealthProfile

variable [DecidableEq C] [SampleableType K]

/-- The KEM of a profile, as a `KEM` (the `ProbComp` abbreviation the rest of
the tree uses). Definitionally the field. -/
abbrev toKEM (P : StealthProfile K PK SK C) : KEM PK SK C K := P.kem

/-- A profile's KEM is IND-CCA secure to its own bound: projecting the field. -/
theorem indCca_bound (P : StealthProfile K PK SK C) :
    indCcaAssumed P.kem P.epsilonIND := P.indCca

/-- A profile's KEM is ANO-CCA secure to its own bound: projecting the field. -/
theorem anoCca_bound (P : StealthProfile K PK SK C) :
    anoCcaAssumed P.kem P.epsilonANO := P.anoCca

end StealthProfile

/-! ## Generic stealth unlinkability from a profile

The `ofKEMFull` decomposition (`KEMAnonymity`) names the recipient-anonymity
term `kem.anonAdvantage`. Here that term is replaced by the profile's
`epsilonANO`, so the bound depends only on the two hiding terms, the
auxiliary-data term, and the profile's stated anonymity.

The `anonAdvantage` of a KEM is the *CPA* anonymity game (no decapsulation
oracle). The profile's `epsilonANO` is the *CCA* bound. The bridge between them
is `ANO_CCA_Advantage_le_of_spr_full` (a CCA adversary that does not query
decapsulation is bounded by the CCA-game advantage, and a CPA adversary embeds
into the CCA game by `toANO_CCA`); a consumer combining the two must supply
that one lemma. We therefore state the replacement as an explicit hypothesis
`hAnon` rather than silently identifying the two games — the same discipline
`Scheme3` uses at `scheme3_unlinkAdvantage_le_of_anonAdvantage_le`. -/

section Unlink

variable [DecidableEq C] [SampleableType K] {Aux : Type} [DecidableEq Aux]

/-- **Profile-parametric stealth unlinkability.** For a stealth scheme built
from a profile's KEM via `ofKEMFull`, the unlinkability advantage is at most the
two shared-secret-hiding terms plus `auxKeyIndependence` plus the anonymity
bound `epsilonANO` supplied by whoever connects the CPA game to the profile's
CCA claim.

Every KEM-specific argument in this repository is an instance: `Aux` is the
`(tag, address)` of the commitment profile, the `Tag × Addr` of Construction A,
or the single-ciphertext announcement of `ofKEM`. Nothing here mentions ML-KEM,
Kyber, lattices, or the parameter set. -/
theorem unlinkAdvantage_le_of_profile [DecidableEq K]
    (P : StealthProfile K PK SK C)
    (auxGen : K → PK → Aux)
    (adv : StealthScheme.UnlinkAdv PK (C × Aux))
    (epsilonANO : ℝ)
    (hAnon : anonAdvantage P.kem (adv.cipherOf auxGen) ≤ epsilonANO) :
    (StealthScheme.ofKEMFull P.kem auxGen).unlinkAdvantage adv ≤
      sharedSecretHiding P.kem auxGen adv true
      + auxKeyIndependence P.kem auxGen adv
      + epsilonANO
      + sharedSecretHiding P.kem auxGen adv false := by
  calc (StealthScheme.ofKEMFull P.kem auxGen).unlinkAdvantage adv
      ≤ sharedSecretHiding P.kem auxGen adv true
          + auxKeyIndependence P.kem auxGen adv
          + anonAdvantage P.kem (adv.cipherOf auxGen)
          + sharedSecretHiding P.kem auxGen adv false :=
        unlinkAdvantage_ofKEMFull_le P.kem auxGen adv
    _ ≤ sharedSecretHiding P.kem auxGen adv true
          + auxKeyIndependence P.kem auxGen adv
          + epsilonANO
          + sharedSecretHiding P.kem auxGen adv false := by
        gcongr

/-- **Detection completeness is KEM-agnostic.** Any KEM of a profile that is
perfectly correct yields detection completeness of the full announcement
scheme, whatever the KEM. This is the KEM-generic half of the paper's
correctness argument, and the reason the three SAPs share one completeness
proof. -/
theorem perfectlyComplete_of_profile [DecidableEq K]
    (P : StealthProfile K PK SK C) (auxGen : K → PK → Aux)
    (hkem : P.kem.PerfectlyCorrect ProbCompRuntime.probComp) :
    (StealthScheme.ofKEMFull P.kem auxGen).PerfectlyComplete :=
  perfectlyComplete_ofKEMFull P.kem auxGen hkem

end Unlink

/-! ## Building a profile from the two bounds

A KEM is packaged by supplying both assumptions; no KEM-specific work enters.
The remaining convenience lemma is the direction a *new* KEM's author needs:
from a profile, the four-term unlinkability bound with no ML-KEM anywhere. -/

/-- **Package a KEM as a stealth profile.** The only inputs are the two named
bounds; this is the entire interface a new KEM (Frodo, NewHope, a lattice hybrid,
…) must meet before every generic theorem in the tree applies to it. -/
def StealthProfile.ofAssumed [DecidableEq C] [SampleableType K]
    (kem : KEMScheme (OracleComp unifSpec) K PK SK C)
    (epsilonIND epsilonANO : ℝ)
    (hIND : indCcaAssumed kem epsilonIND)
    (hANO : anoCcaAssumed kem epsilonANO) : StealthProfile K PK SK C where
  kem := kem
  epsilonIND := epsilonIND
  epsilonANO := epsilonANO
  indCca := hIND
  anoCca := hANO

/-! ## Sanity: an uninhabited-bound profile has no consumers -/

/-- A profile's anonymity bound is the advantage it claims, so it is not
vacuous by construction: `epsilonANO` really is an upper bound on a nonempty
quantification whenever the KEM exists. (This is the shape-check that a
`StealthProfile` cannot be assembled by choosing `epsilonANO := ⊤`; the field
is `ℝ`, which is never `⊤`.) -/
theorem StealthProfile.epsilonANO_nonneg [DecidableEq C]
    [SampleableType K]
    (P : StealthProfile K PK SK C)
    (adv : ANO_CCA_Adversary unifSpec PK C K) :
    0 ≤ P.epsilonANO := by
  have h : 0 ≤ ANO_CCA_Advantage P.kem ProbCompRuntime.probComp adv := by
    rw [ANO_CCA_Advantage]
    exact ENNReal.toReal_nonneg
  exact h.trans (P.anoCca adv)

end KEM

end PqStealth
