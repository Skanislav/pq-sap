import ToMathlib.MeasureTheory.Measure.Bool
import VCVio.CryptoFoundations.KeyEncapMech
import VCVio.EvalDist.Kernel
import VCVio.OracleComp.EvalDist.AnswerMeasure

/-!
# The `probComp` runtime coherence bundle

Discharges, at the canonical `probComp` runtime, the four coherence hypotheses (`heval_pure`, `heval_bind`, `heval_liftProbComp`, `hnf`) of the ANO-CCA reductions.
-/

open OracleComp OracleSpec MeasureTheory

namespace PqStealth

/-! ## The `probComp` runtime coherence bundle, discharged once

The ANO-CCA reductions (`ANO_CCA_Advantage_le_of_spr`, `..._full`) carry the
coherence of a general `ProbCompRuntime` as four explicit hypotheses
(`heval_pure`, `heval_bind`, `heval_liftProbComp`, `hnf`). At the canonical
`probComp` runtime every one of them is a theorem: uniform-spec `OracleComp`s
never fail (pure returns and uniform queries are total, bind preserves
totality), so consumers at `unifSpec`/`probComp` discharge the bundle with
these lemmas instead of re-proving it. -/

/-- The `hnf` totality hypothesis of the ANO-CCA reductions, at `probComp`
(measure mass form; `probComp.evalDist` is `𝒟` definitionally). -/
theorem probComp_hnf : ∀ (mx : OracleComp unifSpec Bool),
    ProbCompRuntime.probComp.evalDist mx {true} +
      ProbCompRuntime.probComp.evalDist mx {false} = 1 := by
  intro mx
  rw [Measure.apply_true_add_apply_false]
  exact evalDist_apply_univ_eq_one mx

/-- The `heval_pure` coherence hypothesis of the ANO-CCA reductions, at
`probComp`: evaluation of a pure return is the Dirac measure. -/
theorem probComp_heval_pure : ∀ {α : Type} [MeasurableSpace α] (a : α),
    ProbCompRuntime.probComp.evalDist (pure a : OracleComp unifSpec α) = Measure.dirac a := by
  intro α _ a
  exact evalDist_pure a

/-- The `heval_bind` coherence hypothesis: evaluation commutes with bind. -/
theorem probComp_heval_bind : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (mx : OracleComp unifSpec α)
    (f : α → OracleComp unifSpec β),
    Measurable (fun a => ProbCompRuntime.probComp.evalDist (f a)) →
    ProbCompRuntime.probComp.evalDist (mx >>= f) =
      Measure.bind (ProbCompRuntime.probComp.evalDist mx)
        fun a => ProbCompRuntime.probComp.evalDist (f a) := by
  intro α β _ _ mx f hf
  exact evalDist_bind mx f hf

/-- The `heval_liftProbComp` coherence hypothesis: the identity lift evaluates
to the plain `ProbComp` distribution (`probComp.evalDist` is `𝒟` definitionally). -/
theorem probComp_heval_liftProbComp : ∀ {α : Type} [MeasurableSpace α] (pc : ProbComp α),
    ProbCompRuntime.probComp.evalDist (ProbCompRuntime.probComp.liftProbComp pc) = 𝒟[pc] := by
  intro α _ pc
  rfl

end PqStealth
