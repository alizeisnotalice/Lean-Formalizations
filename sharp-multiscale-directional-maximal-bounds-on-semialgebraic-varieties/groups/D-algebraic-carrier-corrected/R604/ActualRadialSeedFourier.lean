module
public import R604.ActualRadialSeed
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform Complex
open scoped ENNReal ContDiff FourierTransform SchwartzMap InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

def actualRadialPhase {d:ℕ}(t x:Ambient d):ℂ:=Complex.exp ((2*Real.pi*⟪t,x⟫_ℝ:ℝ)*Complex.I)

theorem actualRadialPhase_norm {d:ℕ}(t x:Ambient d):‖actualRadialPhase t x‖=1:=by
  unfold actualRadialPhase;rw [Complex.norm_exp];simp [Complex.mul_re]

theorem actualRadialSeed_inverse_integral {d:ℕ}(x:Ambient d):
    (𝓕⁻ (actualRadialSeed d)) x=∫t,actualRadialPhase t x*actualRadialSeed d t:=by
  rw [←SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,Real.fourier_eq']
  simp only [inner_neg_right,mul_neg,neg_mul,neg_neg,smul_eq_mul,actualRadialPhase]

theorem actualRadialSeed_phase_integrable {d:ℕ}(x:Ambient d):
    Integrable (fun t=>actualRadialPhase t x*actualRadialSeed d t):=by
  apply (actualRadialSeed d).integrable.mono
  · exact (show Continuous (fun t=>actualRadialPhase t x*actualRadialSeed d t) by unfold actualRadialPhase;fun_prop).aestronglyMeasurable
  · exact ae_of_all _ (fun t=>by simp [norm_mul,actualRadialPhase_norm])

theorem actualRadialSeed_inverse_re {d:ℕ}(x:Ambient d):
    ((𝓕⁻ (actualRadialSeed d)) x).re=∫t,Real.cos (2*Real.pi*⟪t,x⟫_ℝ)*(actualRadialSeed d t).re:=by
  rw [actualRadialSeed_inverse_integral]
  change RCLike.re (∫t,actualRadialPhase t x*actualRadialSeed d t)=_
  rw [←integral_re (actualRadialSeed_phase_integrable x)]
  change (∫t,(actualRadialPhase t x*actualRadialSeed d t).re)=_
  apply integral_congr_ae
  filter_upwards [] with t
  simp [actualRadialPhase,Complex.mul_re,Complex.exp_re,actualRadialSeed_im_zero]

theorem actualRadialSeed_inverse_im {d:ℕ}(x:Ambient d):((𝓕⁻ (actualRadialSeed d)) x).im=0:=by
  rw [actualRadialSeed_inverse_integral]
  change RCLike.im (∫t,actualRadialPhase t x*actualRadialSeed d t)=_
  rw [←integral_im (actualRadialSeed_phase_integrable x)]
  change (∫t,(actualRadialPhase t x*actualRadialSeed d t).im)=_
  let F:=fun t:Ambient d=>Real.sin (2*Real.pi*⟪t,x⟫_ℝ)*(actualRadialSeed d t).re
  have hEq:∀t,(actualRadialPhase t x*actualRadialSeed d t).im=F t:=by
    intro t;simp [F,actualRadialPhase,Complex.mul_im,Complex.exp_im,actualRadialSeed_im_zero]
  simp_rw [hEq]
  have hOdd:∀t,F (-t)= -F t:=by
    intro t
    unfold F
    rw [actualRadialSeed_radial d (-t) t (norm_neg _),inner_neg_left,show 2*Real.pi*(-⟪t,x⟫_ℝ)= -(2*Real.pi*⟪t,x⟫_ℝ) by ring,Real.sin_neg,neg_mul]
  have H:∫t,F (-t)=∫t,F t:=(volume:Measure (Ambient d)).measurePreserving_neg.integral_comp (MeasurableEquiv.neg (Ambient d)).measurableEmbedding _
  simp_rw [hOdd,integral_neg] at H
  linarith

def actualRadialSeedMass (d:ℕ):ℝ:=∫t,(actualRadialSeed d t).re

theorem actualRadialSeedMass_pos (d:ℕ):0<actualRadialSeedMass d:=by
  unfold actualRadialSeedMass
  have hI:Integrable (fun t=>(actualRadialSeed d t).re):=(actualRadialSeed d).integrable.re
  apply (integral_pos_iff_support_of_nonneg (actualRadialSeed_re_nonneg d) hI).2
  have hS:ball (0:Ambient d) (1/32)⊆Function.support (fun t=>(actualRadialSeed d t).re):=by
    intro x hx
    have H:‖x‖<1/32:=by simpa [Metric.mem_ball,dist_zero_right] using hx
    change (actualRadialSeed d x).re≠0
    rw [actualRadialSeed_one H.le];norm_num
  exact (measure_ball_pos volume (0:Ambient d) (by norm_num:0<(1/32:ℝ))).trans_le (measure_mono hS)

theorem actualRadialSeed_inverse_re_lower {d:ℕ}{x:Ambient d}(hx:‖x‖≤1):
    actualRadialSeedMass d/2≤((𝓕⁻ (actualRadialSeed d)) x).re:=by
  rw [actualRadialSeed_inverse_re]
  have hI:Integrable (fun t=>(actualRadialSeed d t).re):=(actualRadialSeed d).integrable.re
  have hI':Integrable (fun t=>Real.cos (2*Real.pi*⟪t,x⟫_ℝ)*(actualRadialSeed d t).re):=by
    apply hI.mono
    · exact (show Continuous (fun t=>Real.cos (2*Real.pi*⟪t,x⟫_ℝ)*(actualRadialSeed d t).re) by fun_prop).aestronglyMeasurable
    · filter_upwards [] with t
      rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have hMono:∀t:Ambient d,(1/2:ℝ)*(actualRadialSeed d t).re≤Real.cos (2*Real.pi*⟪t,x⟫_ℝ)*(actualRadialSeed d t).re:=by
    intro t
    by_cases ht:1/16≤‖t‖
    · rw [actualRadialSeed_zero ht];simp
    · have hInner:|⟪t,x⟫_ℝ|≤1/16:= (abs_real_inner_le_norm t x).trans (by nlinarith [mul_le_mul (le_of_lt (lt_of_not_ge ht)) hx (norm_nonneg x) (by norm_num:0≤(1/16:ℝ))])
      have hAng:|2*Real.pi*⟪t,x⟫_ℝ|≤Real.pi/3:=by
        simp only [abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),abs_of_pos Real.pi_pos]
        exact (mul_le_mul_of_nonneg_left hInner (by positivity:0≤2*Real.pi)).trans (by linarith [Real.pi_pos])
      have hCos:1/2≤Real.cos (2*Real.pi*⟪t,x⟫_ℝ):=by
        rw [←Real.cos_abs,←Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hAng
      exact mul_le_mul_of_nonneg_right hCos (actualRadialSeed_re_nonneg d t)
  have H:=integral_mono (hI.const_mul (1/2:ℝ)) hI' hMono
  rw [integral_const_mul] at H
  unfold actualRadialSeedMass
  linarith
end
end R604
