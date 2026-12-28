module
public import R552.ActualHerglotzRadialDerivative
public import R552.ActualToothBoundaryLimit
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_boundaryDerivative_seam (n : ℕ) (p : StrictExponent) :
    toothBoundaryDerivative n p 1=1 := by
  have hM : circleMinimum n p≠0 := (inv_pos.mpr (circleEvaluation_positive (by linarith [p.2]))).ne'
  unfold toothBoundaryDerivative
  have he : ∀ᵐ t : CirclePoint ∂circleProbability,
      2*toothWeight n p (AddCircle.toCircle t:ℂ)/‖(AddCircle.toCircle t:ℂ)-1‖^2=
        extremalDensity n p t/circleMinimum n p := by
    filter_upwards [actual_circle_ae_ne (s:=1) norm_one] with t ht
    rw [actual_boundaryDerivative_seam_integrand p (Circle.norm_coe _) ht,normalizedExtremalWeight_boundary]
  rw [integral_congr_ae he,integral_div,actual_extremalDensity_integral,div_self hM]

theorem actual_boundaryDerivative_seam_integrable (n : ℕ) (p : StrictExponent) :
    Integrable (fun t : CirclePoint => 2*toothWeight n p (AddCircle.toCircle t:ℂ)/‖(AddCircle.toCircle t:ℂ)-1‖^2) circleProbability := by
  apply ((actual_extremalDensity_integrable n p).div_const (circleMinimum n p)).congr
  filter_upwards [actual_circle_ae_ne (s:=1) norm_one] with t ht
  rw [actual_boundaryDerivative_seam_integrand p (Circle.norm_coe _) ht,normalizedExtremalWeight_boundary]

theorem actual_tooth_root_radial_limit {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) :
    Tendsto (fun r : ℝ => diskToothHerglotz n p ((r:ℂ)*s)/((r:ℂ)-1)) (𝓝[<] 1)
      (𝓝 (-(toothBoundaryDerivative n p s:ℂ))) := by
  have hu : ‖s‖=1 := hs.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  have hi : Integrable (fun t : CirclePoint => 2*toothWeight n p (AddCircle.toCircle t:ℂ)/‖(AddCircle.toCircle t:ℂ)-s‖^2) circleProbability :=
    hs.elim (fun h => by rw [h]; exact actual_boundaryDerivative_seam_integrable n p) (actual_boundaryDerivative_root_integrable p)
  have hS := actual_toothKernel_root_weight_integrable p hs
  have h0 : diskToothHerglotz n p s=0 := hs.elim (fun h => by rw [h]; exact actual_tooth_seam_zero n p) (actual_tooth_root_zero p)
  simpa only [h0,sub_zero] using actual_tooth_radial_derivative_of_integrable p hu hi hS

theorem actual_tooth_root_radial_derivative_pos {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) : 0<toothBoundaryDerivative n p s := by
  rcases hs with rfl|hs
  · rw [actual_boundaryDerivative_seam]; norm_num
  · exact actual_boundaryDerivative_positive p hs

end R552
