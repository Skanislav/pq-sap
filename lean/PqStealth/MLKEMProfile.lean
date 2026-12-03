import PqStealth.KEMProfile
import PqStealth.ANOAssumption

/-!
# ML-KEM-768 as a `StealthProfile`

`KEMProfile` states the IND-CCA and ANO-CCA bounds — and the unlinkability
bound that consumes them — over an arbitrary KEM. This module is the *only*
place ML-KEM-768 is singled out, and it does so in two lines: `mlkem768KEM` is a
KEM, so it is a profile as soon as its two bounds are supplied.

The point is the direction of the implication. Before this module, a consumer
that wanted anonymity had to reach for `mlkem768ANOCCA_assumed`, which hardwires
the FIPS-203 types into its statement. Now that statement is *definitionally*
`KEM.anoCcaAssumed mlkem768KEM`, proved below (`mlkem768AnoCcaAssumed_eq`), so
any theorem stated over a `StealthProfile` applies to ML-KEM-768 and to any other
KEM with the same one-line bridge.

## What is proved here

* `mlkem768AnoCcaAssumed_eq` — the ERC-8441 assumption is the generic one at
  `mlkem768KEM`. Not merely implied: equal by `rfl`, because the generic
  definition was written out to have exactly the concrete statement's shape.
* `mlkem768Profile` — the ML-KEM-768 `StealthProfile`, from that equality and a
  supplied IND-CCA bound.

## What is not

The ML-KEM-768 *values* `epsilonANO`, `epsilonIND` and the reductions proving
them stay where they are: `ANOAssumption` names the ANO-CCA assumption, and the
SPR/MLWE decomposition in `SPRTwoHop` / `ClosedUnlinkability` prices it. This
module proves only that the *interface* is generic, not that ML-KEM is secure —
no more than `KEMProfile` proves any KEM secure.
-/

open OracleComp OracleSpec
open MLKEM MLKEM.Concrete

namespace PqStealth

namespace KEM

/-- **The ERC-8441 ANO-CCA assumption is the generic ANO-CCA assumption at
ML-KEM-768.** Equality, not just implication: `mlkem768ANOCCA_assumed` was
written with the abstract `KEM.ANO_CCA_Advantage` and the concrete FIPS-203
types, so specializing the generic definition reproduces it definitionally. -/
theorem mlkem768AnoCcaAssumed_eq (epsilonANO : ℝ) :
    mlkem768ANOCCA_assumed epsilonANO =
      anoCcaAssumed mlkem768KEM epsilonANO :=
  rfl

/-- The ERC-8441 ANO-CCA assumption, read as the generic one. The forward
direction a consumer needs when it holds the concrete statement and wants to
apply a `StealthProfile` theorem. -/
theorem mlkem768AnoCcaAssumed_toGeneric {epsilonANO : ℝ}
    (h : mlkem768ANOCCA_assumed epsilonANO) :
    anoCcaAssumed mlkem768KEM epsilonANO :=
  mlkem768AnoCcaAssumed_eq epsilonANO ▸ h

/-- **ML-KEM-768 as a stealth profile.** The IND-CCA bound is an input because
neither this tree nor the pinned VCVio proves ML-KEM-768 IND-CCA: the pin
(`1f43ff5`) carries no KEM-level IND-CPA/IND-CCA reduction at all — the
K-PKE lemmas older VCVio had (`kpke_ind_cpa_security` and friends) are gone
from `LatticeCrypto/MLKEM/Security.lean` there. The ANO-CCA bound is an input
for the same reason the ERC states it as an assumption. Supplying both makes
every KEM-generic theorem in `KEMProfile` apply to ML-KEM-768. See
`docs/spr-two-hop.md`. -/
def mlkem768Profile (epsilonIND epsilonANO : ℝ)
    (hIND : indCcaAssumed mlkem768KEM epsilonIND)
    (hANO : anoCcaAssumed mlkem768KEM epsilonANO) :
    StealthProfile SharedSecret
      (EncapsulationKey mlkem768 mlkem768Encoding)
      (DecapsulationKey mlkem768 mlkem768Encoding)
      (Ciphertext mlkem768 mlkem768Encoding) :=
  StealthProfile.ofAssumed mlkem768KEM epsilonIND epsilonANO hIND hANO

end KEM

end PqStealth
