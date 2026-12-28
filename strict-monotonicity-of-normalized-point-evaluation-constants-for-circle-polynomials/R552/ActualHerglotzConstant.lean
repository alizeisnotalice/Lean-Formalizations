module
public import R552.ActualToothODE
public import Mathlib.Analysis.Complex.MeanValue
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def constantHerglotz (w : ℂ) : ℂ := Real.circleAverage (toothKernel w) 0 1

theorem actual_constantHerglotz_inside {w : ℂ} (hw : ‖w‖<1) : constantHerglotz w=1 := by
  have hp : DiffContOnCl ℂ (fun _ : ℂ => (1:ℂ)) (Metric.ball 0 |(1:ℝ)|) :=
    (differentiable_const (c := (1:ℂ)) : Differentiable ℂ (fun _ : ℂ => (1:ℂ))).differentiableOn.diffContOnCl
  have h := hp.circleAverage_smul_div (w:=w) (show w∈Metric.ball 0 |(1:ℝ)| by simpa [Metric.mem_ball,dist_zero_right] using hw)
  simp only [smul_eq_mul,mul_one,sub_zero] at h
  rw [constantHerglotz,actual_circleAverage_haar] 
  rw [actual_circleAverage_haar] at h
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hn (t : CirclePoint) : z t-w≠0 := sub_ne_zero.mpr fun e => by
    have H := Circle.norm_coe (AddCircle.toCircle t)
    change ‖z t‖=1 at H
    rw [e] at H; linarith
  have hi : Integrable (fun t => z t/(z t-w)) circleProbability :=
    (hz.div (hz.sub continuous_const) hn).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (t : CirclePoint) : toothKernel w (z t)=2*(z t/(z t-w))-1 := by
    unfold toothKernel
    field_simp [hn t]
    ring
  change (∫ t,toothKernel w (z t) ∂circleProbability)=1
  simp_rw [he]
  have hi' : Integrable (fun t => 2*(z t/(z t-w))) circleProbability := hi.const_mul _
  rw [integral_sub hi' (integrable_const (1:ℂ)),integral_const_mul,integral_const]
  change (∫ t,z t/(z t-w) ∂circleProbability)=1 at h
  norm_num [h]

theorem actual_toothKernel_mean {w : ℂ} (hw : ‖w‖<1) :
    (∫ t : CirclePoint,toothKernel w (AddCircle.toCircle t:ℂ) ∂circleProbability)=1 := by
  rw [←actual_circleAverage_haar]
  exact actual_constantHerglotz_inside hw

end R552
