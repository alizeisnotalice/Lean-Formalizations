module
public import R552.ActualComparisonMaps
public import R552.ActualUniformInverseBoundary
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem uniformPoisson_im_formula {ρ : ℝ} (z : ℂ) :
    (toothKernel (ρ:ℂ) z).im=(-2*ρ*z.im)/Complex.normSq (z-(ρ:ℂ)) := by
  unfold toothKernel
  rw [Complex.div_im]
  simp only [Complex.add_im,Complex.add_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_im,Complex.ofReal_re,add_zero,sub_zero]
  rw [←sub_div]
  congr 1
  ring

theorem uniform_rotatedWeight_compare {p : ℝ} (hp : 0<p) {u z : ℂ} (hu : ‖u‖=1) (hz : ‖z‖=1)
    (hui : 0<u.im) (hzi : 0<z.im) :
    uniformComplexWeight p (u*conj z)<uniformComplexWeight p (u*z) := by
  have hu1 : ‖u*z‖=1 := by rw [norm_mul,hu,hz,mul_one]
  have hu2 : ‖u*conj z‖=1 := by rw [norm_mul,Complex.norm_conj,hu,hz,mul_one]
  have hsq : ‖1-u*conj z‖^2<‖1-u*z‖^2 := by
    rw [tooth_unit_chord_sq hu1,tooth_unit_chord_sq hu2,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith [mul_pos hui hzi]
  have hlt : ‖1-u*conj z‖<‖1-u*z‖ := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (norm_nonneg _) h]
  unfold uniformComplexWeight
  exact Real.rpow_lt_rpow (by positivity) (div_lt_div_of_pos_right hlt (by norm_num)) hp

theorem uniformHerglotz_im_negative_angular {p ρ : ℝ} (hp : 0<p) (hρ0 : 0<ρ) (hρ1 : ρ<1)
    {u : ℂ} (hu : ‖u‖=1) (hui : 0<u.im) :
    (uniformHerglotz p ((ρ:ℂ)*u)).im<0 := by
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let K (t : CirclePoint) := (toothKernel (ρ:ℂ) (z t)).im
  let V (t : CirclePoint) := uniformComplexWeight p (u*z t)
  let f (t : CirclePoint) := K t*V t
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hR : ‖(ρ:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ0]; exact hρ1
  have hK : Continuous K := Complex.continuous_im.comp (actual_toothKernel_inside_continuous hR)
  have hV : Continuous V := (uniformComplexWeight_continuous hp).comp (continuous_const.mul hz)
  have hU : u≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  have hC : ‖(ρ:ℂ)*u‖<1 := by rw [norm_mul,hu,mul_one]; exact hR
  have hrot := actual_circle_rotated_integral (fun ζ=>toothKernel ((ρ:ℂ)*u) ζ*(uniformComplexWeight p ζ:ℂ)) hu
  have he (t : CirclePoint) : toothKernel ((ρ:ℂ)*u) (u*z t)*(uniformComplexWeight p (u*z t):ℂ)=toothKernel (ρ:ℂ) (z t)*(V t:ℂ) := by
    rw [toothKernel_rotation hU]
  change (∫ t,toothKernel ((ρ:ℂ)*u) (u*z t)*(uniformComplexWeight p (u*z t):ℂ) ∂circleProbability)=_ at hrot
  simp_rw [he] at hrot
  have hi : Integrable (fun t=>toothKernel (ρ:ℂ) (z t)*(V t:ℂ)) circleProbability :=
    ((actual_toothKernel_inside_continuous hR).mul (Complex.continuous_ofReal.comp hV)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF : Continuous f := hK.mul hV
  have hfint : Integrable f circleProbability := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hneg (t : CirclePoint) : K (-t) = -K t := by
    unfold K z
    rw [AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
    have H (v : ℂ) : toothKernel (ρ:ℂ) (conj v)=conj (toothKernel (ρ:ℂ) v) := by
      unfold toothKernel
      rw [map_div₀,map_add,map_sub,Complex.conj_ofReal]
    rw [H,Complex.conj_im]
  have heq (t : CirclePoint) : f t+f (-t)=K t*(V t-V (-t)) := by unfold f; rw [hneg]; ring
  have hsign (t : CirclePoint) (ht : 0<(z t).im) : f t+f (-t)<0 := by
    rw [heq]
    have hk : K t<0 := by
      unfold K
      rw [uniformPoisson_im_formula]
      exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hρ0 ht])
        (Complex.normSq_pos.mpr (sub_ne_zero.mpr (by intro h; have H := congrArg norm h; rw [show ‖z t‖=1 from Circle.norm_coe _] at H; linarith)))
    have hv : V (-t)<V t := by
      unfold V z
      rw [AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
      exact uniform_rotatedWeight_compare hp hu (Circle.norm_coe _) hui ht
    exact mul_neg_of_neg_of_pos hk (sub_pos.mpr hv)
  have hnn (t : CirclePoint) : f t+f (-t)≤0 := by
    rcases lt_trichotomy 0 (z t).im with H|H|H
    · exact (hsign t H).le
    · have hk : K t=0 := by unfold K; rw [uniformPoisson_im_formula,←H,mul_zero,zero_div]
      rw [heq,hk,zero_mul]
    · have H' : 0<(z (-t)).im := by
        unfold z
        rw [AddCircle.toCircle_neg,Circle.coe_inv_eq_conj,Complex.conj_im]
        exact neg_pos.mpr H
      have h := (hsign (-t) H').le
      simpa [neg_neg,add_comm] using h
  let t₀ : CirclePoint := (Real.pi/2:ℝ)
  have ht₀ : 0<(z t₀).im := by
    unfold z t₀
    rw [circle_toCircle_real,Complex.exp_mul_I]
    simp [Complex.sin_ofReal_re,Real.sin_pi_div_two]
  have hstrict := hsign t₀ ht₀
  let g (t : CirclePoint) := f t+f (-t)
  have hg : Continuous g := hF.add (hF.comp continuous_neg)
  letI : Measure.IsOpenPosMeasure circleProbability := inferInstanceAs (Measure.IsOpenPosMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have hgI := hg.neg.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ:=circleProbability)
    (HasCompactSupport.of_compactSpace _) (fun t=>neg_nonneg.mpr (hnn t))
    (x:=t₀) (neg_ne_zero.mpr hstrict.ne)
  change 0<∫ t,-g t ∂circleProbability at hgI
  rw [integral_neg] at hgI
  letI : Measure.IsAddHaarMeasure circleProbability := inferInstanceAs (Measure.IsAddHaarMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  letI : Measure.IsNegInvariant circleProbability := inferInstanceAs (Measure.IsNegInvariant
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have hI := (Measure.measurePreserving_neg circleProbability).integral_comp (Homeomorph.neg CirclePoint).measurableEmbedding f
  have hgInt : (∫ t,g t ∂circleProbability)=2*(∫ t,f t ∂circleProbability) := by
    unfold g
    have hfi : Integrable (fun t=>f (-t)) circleProbability := (hF.comp continuous_neg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add hfint hfi]
    change (∫ t,f t ∂circleProbability)+(∫ t, f (-t) ∂circleProbability)=_
    rw [hI]
    ring
  rw [hgInt] at hgI
  rw [uniformHerglotz_haar,←hrot]
  change RCLike.im (∫ t,toothKernel (ρ:ℂ) (z t)*(V t:ℂ) ∂circleProbability)<0
  rw [←integral_im hi]
  have hterm (t : CirclePoint) : RCLike.im (toothKernel (ρ:ℂ) (z t)*(V t:ℂ))=f t := by
    change (toothKernel (ρ:ℂ) (z t)*(V t:ℂ)).im=_
    simp [f,K,Complex.mul_im]
  simp_rw [hterm]
  linarith

end R552
