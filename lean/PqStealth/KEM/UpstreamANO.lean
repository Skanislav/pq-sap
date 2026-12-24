import PqStealth.KEM.KEMAnonymity.Oracle
import VCVio.CryptoFoundations.KeyEncapMech.ANO

/-!
# Our ANO games against VCVio's `KeyEncapMech.ANO`

`KEMAnonymity` defines its own recipient-anonymity games, with a **ciphertext-only**
adversary: the post-challenge phase sees the challenge ciphertext and never the
encapsulated key. VCVio's `KEMScheme.ANO_CPA_Game` / `ANO_CCA_Game`
(`VCVio.CryptoFoundations.KeyEncapMech.ANO`) use a **key-revealing** adversary
(Grubbs–Maram–Paterson): the post-challenge phase also receives the encapsulated
key. The local adversary class is the strictly weaker one, so the two games are not
interchangeable and the local ones are deliberately not aliases of upstream's.

This module is the bridge. A ciphertext-only adversary embeds as a key-revealing
one that ignores the key argument, and the local advantage is then **equal** to
upstream's advantage of the embedded adversary.

Consequence: any bound that holds for upstream's `ANO_CCA_Advantage` against every
key-revealing adversary (the form in which an ANO-CCA statement about ML-KEM would
eventually be proved upstream) yields the local bound for every ciphertext-only
adversary, by instantiating it at the embedding. The converse does not hold, since
the key-revealing class is larger.

Nothing here is a security statement about a particular KEM.

## Main definitions

* `PqStealth.KEM.ANO_Adversary.toUpstream`: a ciphertext-only anonymity adversary as a
  key-revealing one that ignores the encapsulated key
* `PqStealth.KEM.ANO_CCA_Adversary.toUpstream`: a ciphertext-only ANO-CCA adversary as a
  key-revealing one that ignores the encapsulated key

## Main statements

* `PqStealth.KEM.ANO_CPA_Advantage_eq_upstream`: local ANO-CPA advantage of a ciphertext-only
  adversary equals upstream's ANO-CPA advantage of its key-ignoring embedding
* `PqStealth.KEM.ANO_CCA_Advantage_eq_upstream`: local ANO-CCA advantage of a ciphertext-only
  adversary equals upstream's ANO-CCA advantage of its key-ignoring embedding

## References

* [GMP22]: the key-revealing anonymity adversary of VCVio's ANO games
-/

open OracleComp OracleSpec MeasureTheory

namespace PqStealth

namespace KEM

variable {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}

/-- A ciphertext-only anonymity adversary as a key-revealing one that ignores the
encapsulated key. -/
def ANO_Adversary.toUpstream (kem : KEMScheme (OracleComp spec) K PK SK C)
    (adv : ANO_Adversary spec PK C) : kem.ANO_CPA_Adversary where
  State := adv.State
  preChallenge := adv.preChallenge
  postChallenge st c _ := adv.postChallenge st c

/-- The local ANO-CPA advantage of a ciphertext-only adversary equals upstream's
ANO-CPA advantage of its key-ignoring embedding. -/
theorem ANO_CPA_Advantage_eq_upstream [OracleSpec.AnswerMeasure spec]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : ANO_Adversary spec PK C) :
    ANO_CPA_Advantage kem runtime adv
      = (kem.ANO_CPA_Advantage runtime (adv.toUpstream kem)).toReal := by
  unfold ANO_CPA_Advantage KEMScheme.ANO_CPA_Advantage Measure.boolBiasAdvantage
  congr 2

/-- A ciphertext-only ANO-CCA adversary as a key-revealing one that ignores the
encapsulated key; the decapsulation oracle is carried over unchanged. -/
def ANO_CCA_Adversary.toUpstream (kem : KEMScheme (OracleComp spec) K PK SK C)
    (adv : ANO_CCA_Adversary spec PK C K) : kem.ANO_CCA_Adversary where
  State := adv.State
  preChallenge := adv.preChallenge
  postChallenge st c _ := adv.postChallenge st c

/-- The local ANO-CCA advantage of a ciphertext-only adversary equals upstream's
ANO-CCA advantage of its key-ignoring embedding. -/
theorem ANO_CCA_Advantage_eq_upstream [OracleSpec.AnswerMeasure spec] [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : ANO_CCA_Adversary spec PK C K) :
    ANO_CCA_Advantage kem runtime adv
      = (kem.ANO_CCA_Advantage runtime (adv.toUpstream kem)).toReal := by
  unfold ANO_CCA_Advantage KEMScheme.ANO_CCA_Advantage Measure.boolBiasAdvantage
  congr 2

end KEM

end PqStealth
