module
public import Gap.Recovery.Section10.ActualPhaseP30RemovedFisherTail
public import Gap.Selection.LocalizedHeatPlateau
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

theorem phaseUpperCutoff_derivative_uniform :
    ∃ B≥0,∀ ℓ>0,∀ m,|deriv (phaseUpperCutoff ℓ) m|≤B/ℓ:=by
  obtain ⟨B,hB,hBound⟩:=smoothTransition_derivative_bound
  refine ⟨B,zero_le_one.trans hB,?_⟩
  intro ℓ hℓ m
  have hA:HasDerivAt (fun x:ℝ=>(x-ℓ)/ℓ) (1/ℓ) m:=
    ((hasDerivAt_id m).sub_const ℓ).div_const ℓ
  have hS:HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((m-ℓ)/ℓ)) ((m-ℓ)/ℓ):=
    ( (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) _).hasDerivAt
  have hDer:= (hS.comp m hA).const_sub (1:ℝ)
  have hEq:phaseUpperCutoff ℓ=(fun x=>1-Real.smoothTransition ((x-ℓ)/ℓ)):=by
    funext x
    unfold phaseUpperCutoff risingCutoff
    rw [show 2*ℓ-ℓ=ℓ by ring]
  rw [hEq]
  change |deriv (fun x=>1-(Real.smoothTransition ∘ fun x=>(x-ℓ)/ℓ) x) m|≤B/ℓ
  rw [hDer.deriv,abs_neg,abs_mul,abs_of_nonneg (show 0≤(1:ℝ)/ℓ by positivity)]
  exact (mul_le_mul_of_nonneg_right (hBound _) (by positivity)).trans_eq (by ring)
end YauGap.Recovery
