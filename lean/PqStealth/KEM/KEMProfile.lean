import PqStealth.KEM.KEMAnonymity.Basic
import PqStealth.KEM.KEMAnonymity.Oracle
import PqStealth.KEM.KEMAnonymity.StealthScheme
import VCVio.CryptoFoundations.KeyEncapMech

/-!
# KEM-generic stealth unlinkability, through a named ANO-CCA reduction

Every result here is *about a KEM* rather than about ML-KEM in particular, stated
over an arbitrary `KEMScheme (OracleComp unifSpec) K PK SK C`. Which KEM a stealth
scheme instantiates (ML-KEM-768, a Ring-LWE KEM, an LWE KEM, or a hybrid) is then a
witness of these statements, not a re-derivation of them. This mirrors the structure of
Mikić–Srbakoski–Praška, *Post-Quantum Stealth Address Protocols* (ePrint 2025/112),
where the LWE-, RLWE- and MLWE-SAPs differ only in the underlying KEM.

## What is stated here

* **`anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`**: the CPA anonymity advantage of a
  one-phase adversary *equals* the ANO-CCA advantage of its oracle-ignoring embedding
  `unlinkToANO`. The equality is exact, so the CCA notion adds no loss at this step.
* **`unlinkAdvantage_le_of_anoCca`**: for a stealth scheme built from a KEM by
  `ofKEMFull`, unlinkability is bounded by the two shared-secret-hiding terms, the
  auxiliary-data term, and the ANO-CCA advantage **of a named adversary**,
  `(unlinkToANO (adv.cipherOf auxGen)).toANO_CCA`. The bound is
  `Adv(namedReduction adv)`: nothing is quantified over all adversaries.

## What is deliberately not here

There is no `indCcaAssumed`, `anoCcaAssumed` or `StealthProfile`. Those stated
"every adversary has advantage at most `ε`", which no real KEM satisfies at a useful `ε`:
an unbounded adversary can test whether the challenge ciphertext lies in the
encapsulation image of one recipient's key, or recover a secret key from its public key.
**A query budget would not repair this.** VCVio's cost models charge oracle queries only,
and internal computation is free; the attack needs almost no queries, since ML-KEM's
secret has small coefficients and candidates can be checked without further queries.
MLWE hardness is a computational assumption, so the meaningful form is a reduction,
`Adv(adv) ≤ f(redAdv adv)`, as in `HybridMLKEM`.

A concrete KEM's anonymity is therefore *cited* as the value
`ANO_CCA_Advantage kem runtime (R adv)` for the named adversary `R adv`, and bounded by
a reduction to MLWE once that reduction exists (the Fujisaki–Okamoto lift,
`docs/active-security/fo-anonymity-lift.md`). Query counting stays relevant for the decapsulation-query
term of the CCA lift.
-/

open OracleComp OracleSpec

namespace PqStealth

namespace KEM

variable {K PK SK C : Type}

/-! ## The CPA → CCA anonymity bridge

The `ofKEMFull` decomposition names the **CPA** anonymity game `anonAdvantage` (no
decapsulation oracle), while a CCA adversary may query decapsulation. The one-phase
`UnlinkAdv` embeds into the two-phase CCA adversary by ignoring the oracle, and the two
games then coincide exactly, so the CPA term is the advantage of a named CCA adversary.

The embedding is `ANO_Adversary.toANO_CCA`, and the equality uses the phase-identity
lemmas of `KEMAnonymity`: the pre-challenge phase is `pure`, and the post-challenge
`simulateQ` collapses by `simulateQ_toANO_CCA`. -/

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

end Bridge

section Unlink

variable [DecidableEq C] [SampleableType K] {Aux : Type} [DecidableEq Aux]

/-- **KEM-generic stealth unlinkability through a named reduction.** For a stealth scheme
built from a KEM via `ofKEMFull`, the unlinkability advantage is at most the two
shared-secret-hiding terms, `auxKeyIndependence`, and the ANO-CCA advantage of the named
adversary `(unlinkToANO (adv.cipherOf auxGen)).toANO_CCA`. The last term replaces the CPA
anonymity slot exactly (`anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`), so the bound is
the ANO-CCA advantage of one concrete adversary, not a bound over all adversaries.

Nothing here mentions ML-KEM, Kyber, lattices, or the parameter set. -/
theorem unlinkAdvantage_le_of_anoCca
    (kem : KEMScheme (OracleComp unifSpec) K PK SK C)
    (auxGen : K → PK → Aux)
    (adv : StealthScheme.UnlinkAdv PK (C × Aux)) :
    (StealthScheme.ofKEMFull kem auxGen).unlinkAdvantage adv ≤
      sharedSecretHiding kem auxGen adv true
      + auxKeyIndependence kem auxGen adv
      + ANO_CCA_Advantage kem ProbCompRuntime.probComp
          ((unlinkToANO (adv.cipherOf auxGen)).toANO_CCA (K := K))
      + sharedSecretHiding kem auxGen adv false := by
  rw [← anonAdvantage_eq_anoCcaAdvantage_unlinkToANO kem (adv.cipherOf auxGen)]
  exact unlinkAdvantage_ofKEMFull_le kem auxGen adv

end Unlink

end KEM

end PqStealth
