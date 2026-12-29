module
public import R532.ShortInteriorTriangle

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap Convolution Interval
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorKernel_eq_fourierInv (m:ℝ→ℂ)(x:ℝ):
    shortInteriorKernel m x=(𝓕⁻ m) x:=by
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  exact ae_of_all _ fun η=>by
    dsimp only
    simp only [Real.inner_apply,smul_eq_mul]
    congr 2
    push_cast
    ring

theorem shortInteriorTriangle_fourier {u:ℝ}(hu:0<u)(x:ℝ):
    shortInteriorKernel (shortInteriorTriangle u) x=(u:ℂ)⁻¹*(shortInteriorKernel (shortInteriorRect u) x)^2:=by
  have H:=Real.fourier_mul_convolution_eq (shortInteriorRect_integrable u) (shortInteriorRect_integrable u) (-x)
  have hC:(shortInteriorRect u ⋆[ContinuousLinearMap.mul ℂ ℂ] shortInteriorRect u)=fun η=>(u:ℂ)*shortInteriorTriangle u η:=
    funext (shortInteriorRect_conv hu)
  rw [hC,←Real.fourierInv_eq_fourier_neg,←Real.fourierInv_eq_fourier_neg] at H
  have HE:∀m:ℝ→ℂ,(𝓕⁻ m) x=shortInteriorKernel m x:=fun m=>(shortInteriorKernel_eq_fourierInv m x).symm
  simp_rw [HE] at H
  rw [shortInteriorKernel_scalar] at H
  have hU:(u:ℂ)≠0:=by exact_mod_cast hu.ne'
  rw [pow_two,←H,←mul_assoc,inv_mul_cancel₀ hU,one_mul]

theorem shortInteriorRect_fourier_interval {u:ℝ}(hu:0<u)(x:ℝ):
    shortInteriorKernel (shortInteriorRect u) x=∫η in (-u/2)..(u/2),Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I):=by
  unfold shortInteriorKernel shortInteriorRect
  have hE:(fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(Icc (-u/2) (u/2)).indicator (fun _:ℝ=>(1:ℂ)) η)=
    (Icc (-u/2) (u/2)).indicator (fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)):=by
    funext η
    by_cases h:η∈Icc (-u/2) (u/2) <;> simp [h]
  rw [hE,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith)]

theorem shortInteriorRect_fourier_bound {u:ℝ}(hu:0<u)(x:ℝ):
    ‖shortInteriorKernel (shortInteriorRect u) x‖≤u:=by
  rw [shortInteriorRect_fourier_interval hu]
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I))
    (C := 1) (a := -u/2) (b := u/2) (fun η _=>by rw [Complex.norm_exp];simp [Complex.mul_re])
  rwa [abs_of_nonneg (by linarith),show u/2- -u/2=u by ring,one_mul] at H

theorem shortInteriorRect_fourier_decay {u:ℝ}(hu:0<u){x:ℝ}(hx:x≠0):
    ‖shortInteriorKernel (shortInteriorRect u) x‖≤1/(Real.pi*|x|):=by
  rw [shortInteriorRect_fourier_interval hu]
  let a:ℂ:=((2*Real.pi*x:ℝ):ℂ)*Complex.I
  have ha:a≠0:=by unfold a;positivity [Real.pi_ne_zero,Complex.I_ne_zero] -- corrected separately
  let F:=fun η:ℝ=>Complex.exp (a*(η:ℂ))/a
  have hD:∀η:ℝ,HasDerivAt F (Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)) η:=by
    intro η
    have H:=(((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=η)).const_mul a).cexp.div_const a)
    have harg:a*(η:ℂ)=((2*Real.pi*η*x:ℝ):ℂ)*Complex.I:=by unfold a;push_cast;ring
    change HasDerivAt F (Complex.exp (a*(η:ℂ))*(a*(1:ℂ))/a) η at H
    rw [harg,mul_one,mul_div_cancel_right₀ _ ha] at H
    exact H
  have hC:Continuous (fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)):=by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _=>hD η) (hC.intervalIntegrable _ _)]
  unfold F
  rw [←sub_div,norm_div]
  have hA:‖a‖=2*Real.pi*|x|:=by
    unfold a
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi)]
  rw [hA]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans_eq ?_
  have hE:∀v:ℝ,‖Complex.exp (a*(v:ℂ))‖=1:=by
    intro v
    unfold a
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  rw [hE,hE]
  field_simp
  <;> ring

theorem shortInteriorTriangle_kernel_bound {u:ℝ}(hu:0<u)(x:ℝ):
    ‖shortInteriorKernel (shortInteriorTriangle u) x‖≤4*u*shortInteriorEnvelope (u*x):=by
  rw [shortInteriorTriangle_fourier hu,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hu.le,norm_pow]
  have hBase:=shortInteriorRect_fourier_bound hu x
  have hComp:=shortInteriorEnvelope_compare (u*x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hComp hu.le |>.trans_eq (by ring))
  by_cases h:|u*x|≤1
  · rw [if_pos h,mul_one]
    calc
      _≤u⁻¹*u^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hBase _) (by positivity)
      _=u:=by field_simp
  · rw [if_neg h,abs_mul,abs_of_pos hu]
    have hx:x≠0:=by intro he;apply h;simp [he]
    have hD:=shortInteriorRect_fourier_decay hu hx
    have hpi:1≤Real.pi:=by linarith [Real.pi_gt_three]
    have hD':‖shortInteriorKernel (shortInteriorRect u) x‖≤1/|x|:=hD.trans (div_le_div_of_nonneg_left (by norm_num) (abs_pos.mpr hx) (by nlinarith [mul_le_mul_of_nonneg_right hpi (abs_nonneg x)]))
    calc
      _≤u⁻¹*(1/|x|)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD' _) (by positivity)
      _=_:=by field_simp <;> ring

end
end R532
