module
public import R604.ActualMixedRegularBezout
public import R604.ActualPolynomialCriticalSystem
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
namespace R604
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_exists_small_regular_value {n:ℕ}(G:Ambient n→Ambient n)(U:Set (Ambient n))
    (hG:∀z∈U,DifferentiableAt ℝ G z)(ε:ℝ)(hε:0<ε):
    ∃v:Ambient n,‖v‖<ε∧∀z∈U,G z=v→
      ∃A:Ambient n≃L[ℝ]Ambient n,HasFDerivAt G A.toContinuousLinearMap z:=by
  let Bad: Set (Ambient n):={z∈U|(fderiv ℝ G z).det=0}
  have hNull:volume (G '' Bad)=0:=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z hz=>(hG z hz.1).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz=>hz.2)
  have hBallPos:0<volume (Metric.ball (0:Ambient n) ε):=Metric.measure_ball_pos volume _ hε
  have hNon:∃v∈Metric.ball (0:Ambient n) ε,v∉G '' Bad:=by
    by_contra h
    push_neg at h
    exact (not_le_of_gt hBallPos) ((measure_mono h).trans_eq hNull)
  obtain ⟨v,hv,hvBad⟩:=hNon
  refine ⟨v,by simpa [Metric.mem_ball,dist_zero_right] using hv,?_⟩
  intro z hz hEq
  have hDet:(fderiv ℝ G z).det≠0:=fun h=>hvBad ⟨z,⟨hz,h⟩,hEq⟩
  let A:Ambient n≃L[ℝ]Ambient n:=(fderiv ℝ G z).toContinuousLinearEquivOfDetNeZero hDet
  refine ⟨A,?_⟩
  have he:A.toContinuousLinearMap=fderiv ℝ G z:=by ext w;rfl
  rw [he]
  exact (hG z hz).hasFDerivAt

def actualFreeGradient {n:ℕ}(f:Ambient n→ℝ)(x:Ambient n):Ambient n:=
  WithLp.toLp 2 (fun i=>fderiv ℝ f x (ambientCoordinateUnit i))

theorem actualFreeGradient_differentiable {n:ℕ}(f:Ambient n→ℝ)(U:Set (Ambient n))
    (hf:AnalyticOnNhd ℝ f U)(x:Ambient n)(hx:x∈U):
    DifferentiableAt ℝ (actualFreeGradient f) x:=by
  apply (analyticAt_ambient_of_coord _ x ?_).differentiableAt
  intro j
  have H:=hf.fderiv x hx
  let L: (Ambient n→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ (ambientCoordinateUnit j)
  exact (L.analyticAt _).comp H

theorem actual_exists_small_regular_gradient_value {n:ℕ}(f:Ambient n→ℝ)
    (U:Set (Ambient n))(hf:AnalyticOnNhd ℝ f U)(ε:ℝ)(hε:0<ε):
    ∃v:Ambient n,‖v‖<ε∧∀z∈U,actualFreeGradient f z=v→
      ∃A:Ambient n≃L[ℝ]Ambient n,HasFDerivAt (actualFreeGradient f) A.toContinuousLinearMap z:=
  actual_exists_small_regular_value (actualFreeGradient f) U
    (actualFreeGradient_differentiable f U hf) ε hε

end
end R604
