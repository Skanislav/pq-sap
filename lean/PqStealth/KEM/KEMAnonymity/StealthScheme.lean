import PqStealth.KEM.KEMAnonymity.Basic
import ToMathlib.MeasureTheory.Measure.Bool
import VCVio.CryptoFoundations.KeyEncapMech
import VCVio.EvalDist.Kernel
import VCVio.OracleComp.EvalDist.AnswerMeasure

/-!
# The KEM-based stealth scheme

`StealthScheme.ofKEM` and the full-announcement scheme, the equality of unlinkability and KEM
anonymity for the former, and the shared-secret-hiding / key-independence / anonymity
decomposition of unlinkability for the latter.

## Main definitions

* `PqStealth.sharedSecretHiding`: shared-secret-hiding advantage on branch `b`: real shared
  secret versus a fresh random key
* `PqStealth.auxKeyIndependence`: with the shared secret idealized, whether the auxiliary data
  betrays which public key built it
* `PqStealth.StealthScheme.ofKEMFull`: stealth scheme from a KEM with a full announcement:
  ciphertext plus `auxGen sharedSecret pk`

## Main statements

* `PqStealth.perfectlyComplete_ofKEMFull`: a recipient always detects an announcement addressed
  to them, given only VCVio's `KEMScheme.PerfectlyCorrect`
* `PqStealth.unlinkAdvantage_ofKEMFull_le`: unlinkability is bounded by anonymity,
  `auxKeyIndependence`, and one shared-secret-hiding term per branch
-/

open OracleComp OracleSpec MeasureTheory

namespace PqStealth

/-! ## The KEM-based stealth scheme and the reduction -/

variable {PK SK C K : Type}

/-- Stealth scheme from a KEM: announcement = ciphertext, detection = "did
decapsulation succeed". A teaching model, not the scheme -- on an
implicit-rejection KEM its `scan` is the constant `true`. -/
def StealthScheme.ofKEM (kem : KEM PK SK C K) : StealthScheme PK SK C where
  keygen := kem.keygen
  announce pk := do
    let (c, _) ← kem.encaps pk
    pure c
  scan sk c := do
    let k ← kem.decaps sk c
    pure k.isSome

/-- **The reduction.** Unlinkability of the KEM-based stealth scheme EQUALS the
KEM's anonymity advantage: with the announcement modelled as the ciphertext, the
two experiments are the same computation. -/
theorem unlinkAdvantage_ofKEM_eq_anonAdvantage
    (kem : KEM PK SK C K) (adv : StealthScheme.UnlinkAdv PK C) :
    (StealthScheme.ofKEM kem).unlinkAdvantage adv = kem.anonAdvantage adv := by
  unfold StealthScheme.unlinkAdvantage KEM.anonAdvantage
  congr 1
  simp only [StealthScheme.UnlinkExp, KEM.AnonExp, StealthScheme.unlinkSetup,
    KEM.anonSetup, StealthScheme.unlinkBranch, KEM.anonBranch,
    StealthScheme.ofKEM, bind_assoc, pure_bind]

/-! ## Folding in the view tag and stealth address

The announcement is `(ciphertext, auxGen sharedSecret pk)`. Unlinkability then
rests on three separate things -- shared-secret hiding, key independence of the
auxiliary data, and ciphertext anonymity -- and the bound below names each
rather than merging them. -/

variable {Aux : Type}

/-- Stealth scheme from a KEM with a full announcement: ciphertext plus
`auxGen sharedSecret pk`. Detection recomputes the auxiliary data from the
decapsulated secret and the recipient's OWN key, hence the `SK × PK` state. -/
def StealthScheme.ofKEMFull [DecidableEq Aux] (kem : KEM PK SK C K)
    (auxGen : K → PK → Aux) : StealthScheme PK (SK × PK) (C × Aux) where
  keygen := do
    let ks ← kem.keygen
    pure (ks.1, (ks.2, ks.1))
  announce pk := do
    let ck ← kem.encaps pk
    pure (ck.1, auxGen ck.2 pk)
  scan sk ca := do
    let k? ← kem.decaps sk.1 ca.1
    pure (k?.elim false fun k => decide (ca.2 = auxGen k sk.2))

/-- **Detection completeness.** A recipient always detects an announcement
addressed to them, given only VCVio's `KEMScheme.PerfectlyCorrect`. -/
theorem perfectlyComplete_ofKEMFull [DecidableEq K] [DecidableEq Aux]
    (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (hkem : kem.PerfectlyCorrect ProbCompRuntime.probComp) :
    (StealthScheme.ofKEMFull kem auxGen).PerfectlyComplete := by
  have hCE : (StealthScheme.ofKEMFull kem auxGen).CorrectExp =
      (do let a ← kem.run
          pure (a.2.2.elim false fun k => decide (auxGen a.2.1.2 a.1.1 = auxGen k a.1.1))) := by
    simp only [StealthScheme.CorrectExp, StealthScheme.ofKEMFull, KEM.run,
      bind_assoc, pure_bind]
  rw [StealthScheme.PerfectlyComplete, hCE]
  have hinner1 : Pr{let a ← kem.run}[decide (a.2.2 = some a.2.1.2) = true] = 1 := by
    have hpr : Pr{let a ← kem.run}[decide (a.2.2 = some a.2.1.2) = true] =
        Pr{let x ← KEMScheme.correctnessExperiment kem}[x = true] := by
      simp only [KEM.correctExp_eq (kem := kem), bind_pure_comp, prEvent_norm]
    rw [hpr, prEvent_eq_evalDist_singleton]
    exact hkem
  have himp : ∀ a ∈ support kem.run,
      (decide (a.2.2 = some a.2.1.2) = true) →
      ((a.2.2.elim false fun k =>
        decide (auxGen a.2.1.2 a.1.1 = auxGen k a.1.1)) = true) := by
    intro a _ ha
    simp only [decide_eq_true_eq] at ha
    rw [show a.2.2 = some a.2.1.2 from ha]
    simp only [Option.elim_some]
    rfl
  simp only [bind_pure_comp]
  rw [prEvent_map kem.run
    (fun a => a.2.2.elim false fun k =>
      decide (auxGen a.2.1.2 a.1.1 = auxGen k a.1.1)) (· = true)]
  apply le_antisymm (prEvent_le_one _) _
  calc (1 : ENNReal) = Pr{let a ← kem.run}[decide (a.2.2 = some a.2.1.2) = true] :=
        hinner1.symm
    _ ≤ Pr{let a ← kem.run}[
          (a.2.2.elim false fun k =>
            decide (auxGen a.2.1.2 a.1.1 = auxGen k a.1.1)) = true] :=
        prEvent_mono_of_support (m := OracleComp unifSpec) kem.run _ _ himp
/-- The unlinkability prefix of the full-announcement scheme is the KEM's
anonymity prefix: both draw two keypairs and publish the public keys. -/
theorem unlinkSetup_ofKEMFull [DecidableEq Aux] (kem : KEM PK SK C K)
    (auxGen : K → PK → Aux) :
    (StealthScheme.ofKEMFull kem auxGen).unlinkSetup = kem.anonSetup := by
  simp only [StealthScheme.unlinkSetup, KEM.anonSetup, StealthScheme.ofKEMFull,
    bind_assoc, pure_bind]

variable [SampleableType K]

/-- The ciphertext-anonymity adversary induced by a full-announcement one: it
synthesizes the auxiliary data from a FRESH random shared secret and a FIXED
public key, recipient 0's. -/
def StealthScheme.UnlinkAdv.cipherOf
    (adv : StealthScheme.UnlinkAdv PK (C × Aux)) (auxGen : K → PK → Aux) :
    StealthScheme.UnlinkAdv PK C :=
  fun pk0 pk1 c => do
    let k' ← ($ᵗ K)
    adv pk0 pk1 (c, auxGen k' pk0)

variable (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
  (adv : StealthScheme.UnlinkAdv PK (C × Aux))

/-- The intermediate game on branch `b`: same ciphertext and same public key,
but the auxiliary data is built from a fresh random shared secret. -/
def randAuxBranch (b : Bool) (a : PK × PK) : ProbComp Bool := do
  let (c, _) ← kem.encaps (if b then a.2 else a.1)
  let k' ← ($ᵗ K)
  adv a.1 a.2 (c, auxGen k' (if b then a.2 else a.1))

/-- On the `b = 0` branch the intermediate game IS the anonymity game of the
induced ciphertext adversary: `cipherOf` fixes recipient 0's key, which is the
key that branch encapsulates to anyway. -/
theorem randAuxBranch_false :
    randAuxBranch kem auxGen adv false = kem.anonBranch (adv.cipherOf auxGen) false := rfl

variable [DecidableEq Aux]

/-- Shared-secret-hiding advantage on branch `b`: real shared secret versus a
fresh random key, from the SAME public key on both sides. A KEM IND-CPA
advantage (`sharedSecretHiding_eq_indCpaAdvantage`). -/
noncomputable def sharedSecretHiding (b : Bool) : ℝ :=
  ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
      (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv b).boolDistAdvantage
    ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
      randAuxBranch kem auxGen adv b)

/-- **The term the shared-secret-only model was missing.** With the shared secret
already idealized, does the auxiliary data still betray WHICH public key built
it? For this scheme that is the question whether the address blinding hides the spending key. -/
noncomputable def auxKeyIndependence : ℝ :=
  ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
      randAuxBranch kem auxGen adv true).boolDistAdvantage
    (kem.anonSetup >>= kem.anonBranch (adv.cipherOf auxGen) true)

/-- **The faithful reduction.** With the view tag and stealth address folded in,
unlinkability is bounded by anonymity, `auxKeyIndependence`, and one
shared-secret-hiding term per branch. Triangle inequality over `randAuxBranch`. -/
theorem unlinkAdvantage_ofKEMFull_le :
    (StealthScheme.ofKEMFull kem auxGen).unlinkAdvantage adv ≤
      sharedSecretHiding kem auxGen adv true
      + auxKeyIndependence kem auxGen adv
      + kem.anonAdvantage (adv.cipherOf auxGen)
      + sharedSecretHiding kem auxGen adv false := by
  have hQf : kem.anonSetup >>= kem.anonBranch (adv.cipherOf auxGen) false =
      (StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
        randAuxBranch kem auxGen adv false := by
    rw [randAuxBranch_false, unlinkSetup_ofKEMFull]
  rw [StealthScheme.unlinkAdvantage_eq_branchDistAdvantage,
    KEM.anonAdvantage_eq_branchDistAdvantage]
  unfold sharedSecretHiding auxKeyIndependence
  rw [hQf, ProbComp.boolDistAdvantage_comm
    ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
      (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv false)]
  set Pt := (StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
    (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv true
  set Pf := (StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
    (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv false
  set Mt := (StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
    randAuxBranch kem auxGen adv true
  set Mf := (StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
    randAuxBranch kem auxGen adv false
  set Qt := kem.anonSetup >>= kem.anonBranch (adv.cipherOf auxGen) true
  calc Pt.boolDistAdvantage Pf
      ≤ Pt.boolDistAdvantage Mt + Mt.boolDistAdvantage Pf :=
        PFunctor.FreeM.boolDistAdvantage_triangle Pt Mt Pf
    _ ≤ Pt.boolDistAdvantage Mt + (Mt.boolDistAdvantage Qt + Qt.boolDistAdvantage Pf) := by
        gcongr
        exact PFunctor.FreeM.boolDistAdvantage_triangle Mt Qt Pf
    _ ≤ Pt.boolDistAdvantage Mt + (Mt.boolDistAdvantage Qt
          + (Qt.boolDistAdvantage Mf + Mf.boolDistAdvantage Pf)) := by
        gcongr
        exact PFunctor.FreeM.boolDistAdvantage_triangle Qt Mf Pf
    _ = Pt.boolDistAdvantage Mt + Mt.boolDistAdvantage Qt
          + Qt.boolDistAdvantage Mf + Mf.boolDistAdvantage Pf := by
        ring



end PqStealth
