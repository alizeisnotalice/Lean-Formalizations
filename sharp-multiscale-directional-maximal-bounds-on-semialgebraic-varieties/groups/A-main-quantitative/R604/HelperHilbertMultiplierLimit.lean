module
public import R604.ActualBoundedMultiplier
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal FourierTransform Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_ambientL2_norm_sq_integral {n:ℕ}(f:AmbientL2 n):
    ‖f‖^2=∫x,‖f x‖^2:=by
  have hI:Integrable (fun x=>‖f x‖^2):=(memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
  have H:=ambientL2_square n f
  rw [←ENNReal.ofReal_pow (norm_nonneg _),←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>sq_nonneg _)] at H
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg (fun _=>sq_nonneg _))).mp H

theorem actual_bounded_multiplier_dominated_limit {n:ℕ}(m:ℕ→BoundedFrequencySymbol n)
    (l:BoundedFrequencySymbol n)(B:ℝ)(hB:0≤B)(hM:∀j ξ,‖(m j).value ξ‖≤B)(hL:∀ξ,‖l.value ξ‖≤B)
    (hLim:∀ξ,Tendsto (fun j=>(m j).value ξ) atTop (𝓝 (l.value ξ)))(f:AmbientL2 n):
    Tendsto (fun j=>actualBoundedMultiplier (m j) f) atTop (𝓝 (actualBoundedMultiplier l f)):=by
  let F:AmbientL2 n:=𝓕 f
  let H:=fun j:ℕ=>actualBoundedMultiplier (m j) f-actualBoundedMultiplier l f
  have hI:Integrable (fun ξ=>‖F ξ‖^2):=(memLp_two_iff_integrable_sq_norm (Lp.memLp F).aestronglyMeasurable).mp (Lp.memLp F)
  have hD:Tendsto (fun j=>∫ξ,‖((m j).value ξ-l.value ξ)*F ξ‖^2) atTop (𝓝 (∫_:Ambient n,(0:ℝ))):=by
    apply tendsto_integral_of_dominated_convergence (fun ξ=>(2*B)^2*‖F ξ‖^2)
    · intro j
      exact (((m j).measurable.sub l.measurable).mul (Lp.stronglyMeasurable F).measurable).norm.pow_const 2 |>.aestronglyMeasurable
    · exact hI.const_mul _
    · intro j
      filter_upwards [] with ξ
      have h:‖(m j).value ξ-l.value ξ‖≤2*B:=(norm_sub_le _ _).trans (by linarith [hM j ξ,hL ξ])
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)
    · filter_upwards [] with ξ
      simpa using (((hLim ξ).sub (tendsto_const_nhds (x:=l.value ξ))).mul (tendsto_const_nhds (x:=F ξ))).norm.pow 2
  have hEq:∀j,‖H j‖^2=∫ξ,‖((m j).value ξ-l.value ξ)*F ξ‖^2:=by
    intro j
    rw [←Lp.norm_fourier_eq (H j),actual_ambientL2_norm_sq_integral]
    apply integral_congr_ae
    have hFour:(𝓕 (H j):AmbientL2 n)=(𝓕 (actualBoundedMultiplier (m j) f):AmbientL2 n)-𝓕 (actualBoundedMultiplier l f):=by
      unfold H
      exact map_sub (Lp.fourierTransformₗᵢ (Ambient n) ℂ) _ _
    rw [hFour]
    filter_upwards [Lp.coeFn_sub (𝓕 (actualBoundedMultiplier (m j) f):AmbientL2 n) (𝓕 (actualBoundedMultiplier l f):AmbientL2 n),
      actualBoundedMultiplier_fourier_ae (m j) f,actualBoundedMultiplier_fourier_ae l f] with ξ h0 h1 h2
    rw [h0,Pi.sub_apply,h1,h2]
    change ‖(m j).value ξ*F ξ-l.value ξ*F ξ‖^2=_
    rw [sub_mul]
  simp_rw [←hEq,integral_zero] at hD
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hS: Tendsto (fun j=>Real.sqrt (‖H j‖^2)) atTop (𝓝 (Real.sqrt 0)):=Real.continuous_sqrt.continuousAt.tendsto.comp hD
  simpa [H,Real.sqrt_sq (norm_nonneg _)] using hS

end
end R604
