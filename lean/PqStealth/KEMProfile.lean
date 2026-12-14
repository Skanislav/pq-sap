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
identical. The paper's three instantiations are, structurally, three
`StealthProfile`s over one generic chain (subject to the caveat below).

## What is stated here

* **`indCcaAssumed`** — the KEM is IND-CCA secure to `epsilonIND`. This is
  VCVio's `KEMScheme.IND_CCA_Advantage` read as a named `Prop`, so the
  deployed-adversary (decapsulation-querying) confidentiality claim is the
  same shape as the anonymity one.
* **`anoCcaAssumed`** — the KEM is ANO-CCA secure to `epsilonANO`, the game of
  `KEMAnonymity.OracleGames`. A concrete KEM (ML-KEM-768 or another) would
  supply this bound as a named assumption; this module states it
  parametrically.
* **`StealthProfile`** — a bundle: a KEM plus the two bounds. A consumer that
  only needs anonymity quantifies over `StealthProfile` and never mentions
  ML-KEM.
* **`unlinkAdvantage_le_of_profile`** — the profile-parametric unlinkability
  bound: the four-term `ofKEMFull` decomposition with the anonymity slot
  discharged by `epsilonANO`.

## What is deliberately NOT here

The concrete reductions — seeded-MLWE decomposition of the SPR terms, the
implicit-rejection FO lift from ANO-CPA to ANO-CCA, the CRYPTREC side
conditions — are KEM-specific and stay out of this module.

## Caveat: the ε bounds are vacuous, and a query budget would not repair them

`indCcaAssumed` and `anoCcaAssumed` quantify over *every* Lean adversary, and
the `ProbComp` runtime has no cost model. An unbounded adversary can test
whether the challenge ciphertext lies in the encapsulation image of one
recipient's key, or recover a secret key from its public key, so no useful `ε`
satisfies either predicate for a real KEM, and a `StealthProfile` for one is
inhabitable only with a trivial bound. The theorems here are correct as
implications, but cite the per-adversary reductions instead of the ε forms.

A query budget (the `countAllHashes`/`WriterT` idiom of VCVio's SLH-DSA
development) would **not** repair this. VCVio's cost models charge oracle
queries only; internal computation is free. The attack needs almost no queries:
ML-KEM's secret has small coefficients, so given `ρ` and `t` (a few XOF queries
to expand `A`) an adversary enumerates `s`, checks that `t - A·s` is small,
then decrypts or re-encrypt-checks with no further queries. MLWE hardness is a
computational assumption and a query count says nothing about it. The
meaningful form is a reduction, `Adv(adv) ≤ f(redAdv adv)`, as in
`HybridMLKEM`. Query counting stays relevant for the decapsulation-query term
of the CCA lift.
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

This is the parametric statement a concrete KEM instantiates at its own game;
an ML-KEM-768 instance would be this definition at `mlkem768KEM`. Like
`indCcaAssumed` it quantifies over unbounded adversaries, so it holds for a real
KEM only with a trivial `epsilonANO` (see the module docstring). -/
def anoCcaAssumed [DecidableEq C]
    (kem : KEMScheme (OracleComp unifSpec) K PK SK C) (epsilonANO : ℝ) : Prop :=
  ∀ adv : ANO_CCA_Adversary unifSpec PK C K,
    ANO_CCA_Advantage kem ProbCompRuntime.probComp adv ≤ epsilonANO

/-! ## The profile bundle -/

/-- **A KEM with its two security bounds.** This is the object a stealth scheme
is instantiated over: an LWE KEM (Frodo), a Ring-LWE KEM (NewHope), an MLWE KEM
(Kyber / ML-KEM), a hybrid — anything that supplies these fields. The
`epsilon*` fields are real numbers, not `⊤`, which is the *shape* of a concrete
bound (concrete parameters, not asymptotics). It is not yet one: `indCcaAssumed`
and `anoCcaAssumed` quantify over all (unbounded) Lean adversaries and
`ProbComp` has no cost model, so for a real KEM a profile exists only with a
trivial `ε`, and a query budget would not change that (module docstring). Cite
the per-adversary reductions rather than a profile's `ε`. -/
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
is proved in §"The CPA → CCA anonymity bridge" below
(`anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`): the one-phase adversary embeds
into the two-phase CCA game by `toANO_CCA`, which never queries the oracle, and
the two games coincide exactly. So the capstone consumes `P.epsilonANO` with no
extra hypothesis — the CCA notion's cost is already inside `epsilonANO`. -/

/-! ## The CPA → CCA anonymity bridge

The `ofKEMFull` decomposition names the **CPA** anonymity game `anonAdvantage`
(no decapsulation oracle), while a `StealthProfile` carries the **CCA** bound
`εANO`. Those are different games — a CCA adversary may query decapsulation —
so the profile's field cannot be substituted for the capstone's slot without a
bridge. This section proves it: the one-phase `UnlinkAdv` embeds into the
two-phase CCA adversary by ignoring the oracle, and the two games then coincide
exactly, so a CPA advantage is bounded by any CCA bound.

The embedding is exactly `ANO_Adversary.toANO_CCA`, and the equality uses the
phase-identity lemmas of `KEMAnonymity`: the pre-challenge phase is `pure`, and
the post-challenge `simulateQ` collapses by `simulateQ_toANO_CCA`. Because the
two games are *equal* rather than merely close, no cryptographic loss enters
here — the cost of the CCA notion is already inside `εANO`'s value. -/

section Bridge

variable [DecidableEq C]

/-- Embed a one-phase unlinkability adversary into the two-phase anonymity
game. The pre-challenge phase publishes both keys unchanged (`State` carries
them), and the post-challenge phase applies the adversary to the challenge
ciphertext. No decapsulation query is ever issued. -/
def unlinkToANO (adv : StealthScheme.UnlinkAdv PK C) : ANO_Adversary unifSpec PK C where
  State := PK × PK
  preChallenge pk0 pk1 := pure (pk0, pk1)
  postChallenge st c := adv st.1 st.2 c

set_option maxHeartbeats 1000000 in
/-- **The bridge.** The CPA anonymity advantage of a one-phase adversary equals
the ANO-CCA advantage of its oracle-ignoring embedding.

The two games differ only in the phases the embedding makes inert: the
pre-challenge phase is `pure`, the post-challenge `simulateQ` collapses by
`simulateQ_toANO_CCA`, and the decapsulation oracle is never queried. So the
equality is exact — this is a statement about which game the term denotes, not
a reduction with a loss. -/
theorem anonAdvantage_eq_anoCcaAdvantage_unlinkToANO
    (kem : KEMScheme (OracleComp unifSpec) K PK SK C)
    (adv : StealthScheme.UnlinkAdv PK C) :
    anonAdvantage kem adv =
      ANO_CCA_Advantage kem ProbCompRuntime.probComp
        ((unlinkToANO adv).toANO_CCA (K := K)) := by
  have hpre : ∀ (sk0 sk1 : SK) (pk0 pk1 : PK),
      simulateQ (anoPreChallengeImpl kem sk0 sk1)
        (simulateQ HasQuery.toQueryImpl (pure (pk0, pk1) : ProbComp (PK × PK)))
        = (pure (pk0, pk1) : ProbComp (PK × PK)) :=
    fun _ _ _ _ => simulateQ_toANO_CCA _ _
  have hpost : ∀ (sk0 sk1 : SK) (pk0 pk1 : PK) (c : C),
      simulateQ (anoPostChallengeImpl kem sk0 sk1 c)
        (simulateQ HasQuery.toQueryImpl (adv pk0 pk1 c)) = adv pk0 pk1 c :=
    fun _ _ _ _ _ => simulateQ_toANO_CCA _ _
  have hgame : ANO_CCA_Game kem ProbCompRuntime.probComp
      ((unlinkToANO adv).toANO_CCA (K := K)) = 𝒟[KEM.AnonExp kem adv] := by
    rw [ANO_CCA_Game, ProbCompRuntime.probComp_evalDist]
    simp only [unlinkToANO, ANO_Adversary.toANO_CCA, KEM.AnonExp, KEM.anonSetup,
      KEM.anonBranch, hpre, hpost, pure_bind, bind_assoc]
    rfl
  unfold anonAdvantage ANO_CCA_Advantage
  rw [hgame]
  rfl

/-- **A profile's ANO-CCA bound applies to the CPA anonymity term.** This is the
consumer-facing form: given a profile, the anonymity slot of the `ofKEMFull`
decomposition is bounded by the profile's own `εANO`, with no hand-written
hypothesis at the call site. -/
theorem anonAdvantage_le_epsilonANO [SampleableType K]
    (P : StealthProfile K PK SK C)
    (adv : StealthScheme.UnlinkAdv PK C) :
    anonAdvantage P.kem adv ≤ P.epsilonANO := by
  rw [anonAdvantage_eq_anoCcaAdvantage_unlinkToANO P.kem adv]
  exact P.anoCca _

end Bridge

section Unlink

variable [DecidableEq C] [SampleableType K] {Aux : Type} [DecidableEq Aux]

/-- **Profile-parametric stealth unlinkability.** For a stealth scheme built
from a profile's KEM via `ofKEMFull`, the unlinkability advantage is at most the
two shared-secret-hiding terms plus `auxKeyIndependence` plus the profile's own
`epsilonANO`. The last of these needs no hypothesis: `anonAdvantage_le_epsilonANO`
derives it from the profile's `anoCca` field, so the CCA bound discharges the
CPA slot in the decomposition.

Every KEM-specific argument in this repository is an instance: `Aux` is the
`(tag, address)` of the commitment profile, the `Tag × Addr` of Construction A,
or the single-ciphertext announcement of `ofKEM`. Nothing here mentions ML-KEM,
Kyber, lattices, or the parameter set. The bound is only as informative as
`P.epsilonANO`, which for a real KEM is trivial (module-docstring caveat); the
per-adversary `unlinkAdvantage_ofKEMFull_le` is the form to cite meanwhile. -/
theorem unlinkAdvantage_le_of_profile [DecidableEq K]
    (P : StealthProfile K PK SK C)
    (auxGen : K → PK → Aux)
    (adv : StealthScheme.UnlinkAdv PK (C × Aux)) :
    (StealthScheme.ofKEMFull P.kem auxGen).unlinkAdvantage adv ≤
      sharedSecretHiding P.kem auxGen adv true
      + auxKeyIndependence P.kem auxGen adv
      + P.epsilonANO
      + sharedSecretHiding P.kem auxGen adv false := by
  calc (StealthScheme.ofKEMFull P.kem auxGen).unlinkAdvantage adv
      ≤ sharedSecretHiding P.kem auxGen adv true
          + auxKeyIndependence P.kem auxGen adv
          + anonAdvantage P.kem (adv.cipherOf auxGen)
          + sharedSecretHiding P.kem auxGen adv false :=
        unlinkAdvantage_ofKEMFull_le P.kem auxGen adv
    _ ≤ sharedSecretHiding P.kem auxGen adv true
          + auxKeyIndependence P.kem auxGen adv
          + P.epsilonANO
          + sharedSecretHiding P.kem auxGen adv false := by
        gcongr
        exact anonAdvantage_le_epsilonANO P _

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

A KEM is packaged by supplying both assumptions; no KEM-specific work enters,
and `unlinkAdvantage_le_of_profile` then gives the four-term unlinkability bound
with no ML-KEM anywhere. -/

/-- **Package a KEM as a stealth profile.** The only inputs are the two named
bounds; this is the interface a new KEM (Frodo, NewHope, a lattice hybrid, …)
must meet for the profile-parametric theorems of this module to apply to it.
Since both predicates range over unbounded adversaries, a real KEM meets it
only with trivial bounds; until a cost model exists this packages a hypothesis,
not a security result. -/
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

/-! ## Sanity: the anonymity bound is nonnegative -/

/-- A profile's anonymity bound dominates a real advantage, so it is
nonnegative whenever an ANO-CCA adversary exists (the quantification is
nonempty). This only rules out a negative `epsilonANO`; `⊤` is excluded by the
field's type `ℝ`. It says nothing about whether a profile with a *small*
`epsilonANO` is inhabited — for a real KEM it is not, since `anoCcaAssumed`
ranges over unbounded adversaries (see the module docstring). -/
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
