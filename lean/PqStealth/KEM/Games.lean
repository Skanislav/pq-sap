import PqStealth.Foundations.Advantage
import PqStealth.Foundations.Blinding

/-!
# The stealth scheme as a game

Proved: `StealthScheme` as an abstract randomized algorithm over VCVio's
`ProbComp` (mirroring its own `AsymmEncAlg` idiom); detection completeness and
the false-positive experiment; unlinkability -- recipient anonymity -- as a
hidden-bit game, and the first hop, `unlinkAdvantage_eq_branchDistAdvantage`:
the advantage IS the advantage of distinguishing an announcement to recipient 1
from one to recipient 0.

Assumed: nothing. The hidden bit selects the RECIPIENT, not the message, so
this is key privacy, not IND-CPA.

## Main definitions

* `PqStealth.StealthScheme`: a stealth address scheme: key generation, sender-side announcing and
  recipient-side detection, all as probabilistic computations
* `PqStealth.StealthScheme.unlinkAdvantage`: unlinkability advantage, the bias of the hidden-bit
  guessing game
* `PqStealth.StealthScheme.UnlinkAdv`: unlinkability adversary: given both public meta-addresses
  and the challenge announcement, guess the recipient
-/

open OracleComp OracleSpec

namespace PqStealth

/-! ## Hidden-bit games with a bit-indexed branch

The games below are indexed by the hidden bit rather than written as an explicit
`if b then real else rand`, so this is the form of VCVio's decomposition lemma
they need. -/

/-- Bias of a hidden-bit guessing game whose branch is selected by the bit:
the distinguishing advantage between the two branches. (Scoped under `PqStealth`
so a future upstream lemma of the same name cannot clash; upstream candidate,
see `docs/maintenance/vcvio-upstream.md`.) -/
theorem ProbComp.boolBiasAdvantage_bind_uniformBool_branch {α : Type} (pref : ProbComp α)
    (branch : Bool → α → ProbComp Bool) :
    (do
      let a ← pref
      let b ← ($ᵗ Bool)
      let z ← branch b a
      pure (b == z)).boolBiasAdvantage
      = (pref >>= branch true).boolDistAdvantage (pref >>= branch false) := by
  unfold PFunctor.FreeM.boolBiasAdvantage PFunctor.FreeM.boolDistAdvantage
  -- Swap the prefix and the hidden-bit draws (measure-level bind commutation,
  -- `VCVio.OracleComp.EvalDist.Measure.evalDist_bind_bind_swap_of_uniform`), then
  -- fold the branch selection into the `if` (support-aware congruence,
  -- `VCVio.OracleComp.Support.bind_congr_of_forall_mem_support`), landing on the
  -- exact coin-branch form `boolBiasAdvantage_coinBranch` proves.
  rw [evalDist_bind_bind_swap_of_uniform (spec := unifSpec)
    (mx := pref) (my := ($ᵗ Bool : ProbComp Bool))
    (f := fun (a : α) (b : Bool) => branch b a >>= fun z => pure (b == z))]
  have hcongr : (($ᵗ Bool : ProbComp Bool) >>= fun b => pref >>= fun (a : α) =>
        branch b a >>= fun z => pure (b == z))
      = (($ᵗ Bool : ProbComp Bool) >>= fun b : Bool =>
          if b = true then (pref >>= branch true) >>= fun z => pure (b == z) else
            (pref >>= branch false) >>= fun z => pure (b == z)) := by
    refine bind_congr_of_forall_mem_support _ ?_
    intro b _
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
  rw [hcongr]
  exact congrArg ENNReal.toReal
    (evalDist_boolBias_bind_coin ($ᵗ Bool : ProbComp Bool) (pref >>= branch true)
      (pref >>= branch false) (evalDist_uniformBool_apply true)
      (evalDist_uniformBool_apply false))

/-- Distinguishing advantage is symmetric: it is the absolute value of a
difference. Used whenever a game hop is traversed in the opposite direction to
the one a definition fixes. -/
theorem ProbComp.boolDistAdvantage_comm (p q : ProbComp Bool) :
    p.boolDistAdvantage q = q.boolDistAdvantage p :=
  PFunctor.FreeM.boolDistAdvantage_comm p q

/-! ## The scheme as an abstract randomized algorithm -/

/-- A stealth address scheme: key generation, sender-side announcing, and
recipient-side detection, all as probabilistic computations. -/
structure StealthScheme (MetaPub MetaPriv Announcement : Type) where
  /-- Recipient key generation: a meta-address and its private counterpart. -/
  keygen : ProbComp (MetaPub × MetaPriv)
  /-- Sender side: publish an announcement for a recipient's meta-address. -/
  announce : MetaPub → ProbComp Announcement
  /-- Recipient side: decide whether an announcement is addressed to us. -/
  scan : MetaPriv → Announcement → ProbComp Bool

namespace StealthScheme

variable {MetaPub MetaPriv Announcement : Type}
  (S : StealthScheme MetaPub MetaPriv Announcement)

/-! ## Detection completeness -/

/-- Completeness experiment: announce to a freshly generated recipient, then
scan with that recipient's secret; should return `true`. -/
def CorrectExp : ProbComp Bool := do
  let (pk, sk) ← S.keygen
  let c ← S.announce pk
  S.scan sk c

/-- The scheme is perfectly complete when detection of an honestly generated
announcement always succeeds. -/
def PerfectlyComplete : Prop := Pr{let x ← S.CorrectExp}[x = true] = 1

/-! ## The false-positive experiment

Detection soundness's counterpart to `CorrectExp`: the scanner is not the
recipient. `falsePositiveRate_ofKEMFull_le` (`DetectionSoundness`) bounds it for
KEM-built schemes. -/

/-- False-positive experiment: two independent recipients, an announcement
addressed to the second, scanned with the first one's private state. `true` is a
false positive. -/
def FalsePositiveExp : ProbComp Bool := do
  let (_, sk0) ← S.keygen
  let (pk1, _) ← S.keygen
  let c ← S.announce pk1
  S.scan sk0 c

/-- False-positive rate: how often a non-recipient's scan fires. `.toReal`
because every advantage in the development is an `ℝ`. -/
noncomputable def falsePositiveRate : ℝ := (Pr{let x ← S.FalsePositiveExp}[x = true]).toReal

/-- Detection soundness within `ε`: a non-recipient false-positives with
probability at most `ε`. The counterpart of `PerfectlyComplete`.

`ε` is an arbitrary real, deliberately: `DetectionSoundness` bounds the rate by named
advantages rather than a closed form, and a scheme whose scan always fires fails every
`ε < 1`. There is no asymptotic shape here — no negligible-function calculus, no security
parameter — because none of the statements need one; a bound of the form `ε = ε(n)` would be
a different definition, not a strengthening of this one. Read a `SoundWithin ε` theorem
together with the concrete `ε` the paper-level description quotes. -/
def SoundWithin (ε : ℝ) : Prop := S.falsePositiveRate ≤ ε

/-! ## Unlinkability (recipient anonymity) -/

/-- Unlinkability adversary: given both public meta-addresses and the challenge
announcement, guess which recipient it is for. A function rather than a
two-phase structure — the games are non-adaptive. -/
abbrev UnlinkAdv (MetaPub Announcement : Type) :=
  MetaPub → MetaPub → Announcement → ProbComp Bool

/-- Shared prefix of the unlinkability game: generate two recipients and publish
both public meta-addresses. -/
def unlinkSetup : ProbComp (MetaPub × MetaPub) := do
  let (pk0, _) ← S.keygen
  let (pk1, _) ← S.keygen
  pure (pk0, pk1)

variable (adv : UnlinkAdv MetaPub Announcement)

/-- The branch of the unlinkability game selected by the hidden bit: the
challenge announcement goes to recipient `b`. -/
def unlinkBranch (b : Bool) (a : MetaPub × MetaPub) : ProbComp Bool := do
  let c ← S.announce (if b then a.2 else a.1)
  adv a.1 a.2 c

/-- Unlinkability experiment: flip a hidden bit, announce to the selected
recipient, and return whether the adversary's guess matches. In VCVio's
hidden-bit form so the branch-decomposition lemma applies directly. -/
def UnlinkExp : ProbComp Bool := do
  let a ← S.unlinkSetup
  let b ← ($ᵗ Bool)
  let z ← S.unlinkBranch adv b a
  pure (b == z)

/-- Unlinkability advantage: the bias of the hidden-bit guessing game. -/
noncomputable def unlinkAdvantage : ℝ := (S.UnlinkExp adv).boolBiasAdvantage

/-- **First game hop.** The unlinkability advantage equals the advantage of
distinguishing an announcement to recipient 1 from one to recipient 0 — the
definitional heart of anonymity. -/
theorem unlinkAdvantage_eq_branchDistAdvantage :
    S.unlinkAdvantage adv =
      (S.unlinkSetup >>= S.unlinkBranch adv true).boolDistAdvantage
      (S.unlinkSetup >>= S.unlinkBranch adv false) :=
  ProbComp.boolBiasAdvantage_bind_uniformBool_branch S.unlinkSetup (S.unlinkBranch adv)

end StealthScheme

end PqStealth
