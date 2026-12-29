module
public import R532.ActualMixedPacketWeight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMixed_dephased_integral_lower (a φ:ℝ→ℝ)(ha:Continuous a)(hφ:Continuous φ)
    {k θ:ℝ}(hk:0≤k)(hA:∀z∈Icc (-1:ℝ) 1,k≤a z)
    (hP:∀z∈Icc (-1:ℝ) 1, |φ z-θ|≤1):
    k/2≤‖∫z:ℝ,(a z:ℂ)*Complex.exp (((φ z:ℝ):ℂ)*Complex.I)*actualMixedProfile z‖:=by
  let F:=fun z:ℝ=>(a z:ℂ)*Complex.exp (((φ z-θ:ℝ):ℂ)*Complex.I)*actualMixedProfile z
  have hF:Continuous F:=(Complex.continuous_ofReal.comp ha).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hφ.sub continuous_const)).mul continuous_const)) |>.mul actualMixedProfile.continuous
  have hF0:∀z∉Icc (-1:ℝ) 1,F z=0:=by
    intro z hz
    have ho:1≤|z|:=by
      by_contra! h
      apply hz
      exact abs_le.mp h.le
    simp [F,actualMixedProfile_support z ho]
  have hFs:HasCompactSupport F:=HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun z hz=>by by_contra h;exact hz (hF0 z h))
  have hI:Integrable F:=hF.integrable_of_hasCompactSupport hFs
  have hG:∀z:ℝ,k/2*actualMixedBump.normed volume z≤(F z).re:=by
    intro z
    by_cases hz:z∈Icc (-1:ℝ) 1
    · have hCos:1/2≤Real.cos (φ z-θ):=by
        have H:=Real.one_sub_sq_div_two_le_cos (x:=φ z-θ)
        have hS: (φ z-θ)^2≤1:=by
          rw [←sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hP z hz) 2).trans_eq (by norm_num)
        linarith
      have H: k*(1/2)≤a z*Real.cos (φ z-θ):=
        mul_le_mul (hA z hz) hCos (by norm_num) (hk.trans (hA z hz))
      have hEq:(F z).re=a z*Real.cos (φ z-θ)*actualMixedBump.normed volume z:=by
        unfold F
        rw [actualMixedProfile_apply,Complex.mul_re,Complex.mul_re,Complex.mul_im,
          Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re]
        simp only [Complex.ofReal_re,Complex.ofReal_im]
        ring
      rw [hEq]
      simpa only [div_eq_mul_inv,one_div,one_mul] using (mul_le_mul_of_nonneg_right H (actualMixedBump.nonneg_normed (μ:=volume) z))
    · have ho:1≤|z|:=by
        by_contra! h
        exact hz (abs_le.mp h.le)
      have he:actualMixedBump.normed volume z=0:=by
        have H:=actualMixedProfile_support z ho
        rw [actualMixedProfile_apply] at H
        exact_mod_cast H
      rw [hF0 z hz,he,mul_zero,Complex.zero_re]
  have hJ:Integrable (fun z=>k/2*actualMixedBump.normed volume z):=actualMixedBump.integrable_normed.const_mul _
  have hBound: k/2≤(∫z,F z).re:=by
    have H:=integral_mono hJ (Complex.reCLM.integrable_comp hI) hG
    rw [integral_const_mul,actualMixedBump.integral_normed,mul_one] at H
    change k/2≤∫ z,(F z).re at H
    have E:(∫z,(F z).re)=(∫z,F z).re:=integral_re (𝕜:=ℂ) hI
    rwa [E] at H
  have hNorm:=Complex.re_le_norm (∫z,F z)
  have hEq:‖∫z,F z‖=‖∫z:ℝ,(a z:ℂ)*Complex.exp (((φ z:ℝ):ℂ)*Complex.I)*actualMixedProfile z‖:=by
    have he:(∫z,F z)=Complex.exp (((-θ:ℝ):ℂ)*Complex.I)*
        ∫z:ℝ,(a z:ℂ)*Complex.exp (((φ z:ℝ):ℂ)*Complex.I)*actualMixedProfile z:=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun z=>by
        unfold F
        have H:((φ z-θ:ℝ):ℂ)*Complex.I=(((-θ:ℝ):ℂ)*Complex.I)+((φ z:ℝ):ℂ)*Complex.I:=by push_cast;ring
        rw [H,Complex.exp_add]
        ring)
    rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  rw [←hEq]
  exact hBound.trans hNorm

theorem actualMixedPacket_phase_lower {α s γ κ τ N h t x k θ:ℝ}
    (hα:0<α)(hh:0<h)(hk:0≤k)
    (hA:∀z∈Icc (-1:ℝ) 1,k≤actualMixedWeight s γ κ τ (N+z/h))
    (hP:∀z∈Icc (-1:ℝ) 1,|x*(N+z/h)+t*|N+z/h|^α-θ|≤1):
    k/(4*Real.pi)≤‖actualEndpointMultiplier α s γ κ τ t x (actualMixedPacket N hh)‖:=by
  let a:=fun z:ℝ=>actualMixedWeight s γ κ τ (N+z/h)
  let φ:=fun z:ℝ=>x*(N+z/h)+t*|N+z/h|^α
  have ha:Continuous a:=(actualMixedWeight_continuous _ _ _ _).comp (continuous_const.add (continuous_id.div_const _))
  have hφ:Continuous φ:=(continuous_const.mul (continuous_const.add (continuous_id.div_const _))).add
    (continuous_const.mul ((Real.continuous_rpow_const hα.le).comp
      (continuous_const.add (continuous_id.div_const _)).abs))
  have H:=actualMixed_dephased_integral_lower a φ ha hφ hk hA hP
  rw [actualMixedPacket_evolution α s γ κ τ t x N hh,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  change k/(4*Real.pi)≤‖∫z:ℝ,(a z:ℂ)*Complex.exp (((φ z:ℝ):ℂ)*Complex.I)*actualMixedProfile z‖/(2*Real.pi)
  rw [show k/(4*Real.pi)=k/2/(2*Real.pi) by ring]
  exact div_le_div_of_nonneg_right H (by positivity)

theorem actualMixedPacket_annular {N h:ℝ}(hN:2≤N)(hh:0<h)(hW:2≤h*N):
    ∀z∈Icc (-1:ℝ) 1,N+z/h∈Icc (N/2) (2*N):=by
  intro z hz
  have hC:1/h≤N/2:=by
    apply (div_le_iff₀ hh).2
    nlinarith only [hW]
  have hLo: -1/h≤z/h:=div_le_div_of_nonneg_right hz.1 hh.le
  have hUp:z/h≤1/h:=div_le_div_of_nonneg_right hz.2 hh.le
  rw [neg_div] at hLo
  exact ⟨by linarith,by linarith⟩

end
end R532
