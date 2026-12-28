module
public import R552.ActualHerglotzRadialBound
public import R552.ActualToothRootDerivative
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

/-- Genuine radial quotient limit, derived from the actual weighted Cauchy
integral and its squared-chord domination. No boundary extension theorem is
assumed; the hypothesis is only integrability of the explicit weight. -/
theorem actual_tooth_radial_derivative_of_integrable {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : ‖s‖=1)
    (hInt : Integrable (fun t : CirclePoint => 2*toothWeight n p (AddCircle.toCircle t:ℂ)/‖(AddCircle.toCircle t:ℂ)-s‖^2) circleProbability)
    (hS : Integrable (fun t : CirclePoint => toothKernel s (AddCircle.toCircle t:ℂ)*
      (toothWeight n p (AddCircle.toCircle t:ℂ):ℂ)) circleProbability) :
    Tendsto (fun r : ℝ => (diskToothHerglotz n p ((r:ℂ)*s)-diskToothHerglotz n p s)/((r:ℂ)-1))
      (𝓝[<] 1) (𝓝 (-(toothBoundaryDerivative n p s:ℂ))) := by
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let V (t : CirclePoint) : ℝ := toothWeight n p (z t)
  let F (r : ℝ) (t : CirclePoint) : ℂ :=
    (2*z t*s/((z t-(r:ℂ)*s)*(z t-s)))*(V t:ℂ)
  let g (t : CirclePoint) : ℝ := 2*(2*V t/‖z t-s‖^2)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hV : Continuous V := (toothWeight_continuous n p).comp hz
  have hu (t : CirclePoint) : ‖z t‖=1 := Circle.norm_coe _
  have ha : ∀ᵐ t ∂circleProbability,z t≠s := actual_circle_ae_ne hs
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, 1/2≤r ∧ r<1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (1/2:ℝ)<1 by norm_num))] with r hr1 hr2
    exact ⟨hr2.le,hr1⟩
  have hd : Tendsto (fun r : ℝ => ∫ t,F r t ∂circleProbability) (𝓝[<] 1)
      (𝓝 (∫ t,F 1 t ∂circleProbability)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact Eventually.of_forall fun r => (((((continuous_const.mul hz).mul continuous_const).measurable.div
        (((hz.sub continuous_const).mul (hz.sub continuous_const)).measurable)).mul
        (Complex.continuous_ofReal.comp hV).measurable).aestronglyMeasurable)
    · filter_upwards [hr] with r hr
      filter_upwards [ha] with t ht
      unfold F g
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (toothWeight_nonnegative (n:=n) p (hu t))]
      have H := mul_le_mul_of_nonneg_right (toothKernel_radial_derivative_bound (hu t) hs ht hr.1)
        (toothWeight_nonnegative (n:=n) p (hu t))
      convert H using 1 <;> ring
    · exact hInt.const_mul 2
    · filter_upwards [ha] with t ht
      apply ContinuousAt.continuousWithinAt
      unfold F
      apply ContinuousAt.mul _ continuousAt_const
      exact continuousAt_const.div ((continuousAt_const.sub (Complex.continuous_ofReal.mul continuous_const).continuousAt).mul
        continuousAt_const) (by simp [sub_ne_zero.mpr ht])
  have hEq : ∀ᶠ r : ℝ in 𝓝[<] 1,
      (diskToothHerglotz n p ((r:ℂ)*s)-diskToothHerglotz n p s)/((r:ℂ)-1)=
      ∫ t,F r t ∂circleProbability := by
    filter_upwards [hr] with r hr
    have hw : ‖(r:ℂ)*s‖<1 := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hs,mul_one,abs_of_nonneg (by linarith)]; exact hr.2
    have hK : Continuous (fun t : CirclePoint => toothKernel ((r:ℂ)*s) (z t)) := by
      unfold toothKernel
      exact (hz.add continuous_const).div (hz.sub continuous_const) fun t => sub_ne_zero.mpr fun h => by
        have H := hu t; rw [h] at H; linarith
    have hI : Integrable (fun t : CirclePoint => toothKernel ((r:ℂ)*s) (z t)*(V t:ℂ)) circleProbability :=
      (hK.mul (Complex.continuous_ofReal.comp hV)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [toothWeight_haar_eq,toothWeight_haar_eq,←integral_sub hI hS,←integral_div]
    apply integral_congr_ae
    filter_upwards [ha] with t ht
    have hden : z t≠(r:ℂ)*s := by intro h; have H := hu t; rw [h] at H; linarith
    change (toothKernel ((r:ℂ)*s) (z t)*(V t:ℂ)-toothKernel s (z t)*(V t:ℂ))/((r:ℂ)-1)=F r t
    rw [←sub_mul, mul_div_right_comm,toothKernel_radial_difference ht (ne_of_lt hr.2) hden]
  have hlim : (∫ t,F 1 t ∂circleProbability)=-(toothBoundaryDerivative n p s:ℂ) := by
    have H : ∀ᵐ t ∂circleProbability,F 1 t= -((2*V t/‖z t-s‖^2:ℝ):ℂ) := by
      filter_upwards [ha] with t ht
      unfold F
      have he := toothBoundaryDerivative_kernel hs (hu t) ht
      push_cast at he
      simp only [Complex.ofReal_one,one_mul,←pow_two]
      push_cast
      linear_combination -(V t:ℂ)*he
    rw [integral_congr_ae H,integral_neg,integral_complex_ofReal]
    rfl
  rw [hlim] at hd
  exact hd.congr' (hEq.mono fun r h => h.symm)

end R552
