module
public import R552.ActualUniformArc
public import R552.ActualToothMapGrowth
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def uniformSlope (p : ℝ) := p/2
def uniformOffset (p : ℝ) := Real.pi-Real.pi*p/2
def uniformPeriod (p : ℝ) := Real.pi*p
def uniformD (p : ℝ) := Real.log (2^p*uniformMoment p)
def uniformHeightRatio (p : ℝ) (w : ℂ) := ‖1-w‖^p/(2^p*‖uniformHerglotz p w‖)

theorem uniformSlope_pos {p : ℝ} (hp : 1<p) : 0<uniformSlope p := by unfold uniformSlope; linarith

theorem uniformHerglotz_zero (p : ℝ) : uniformHerglotz p 0=(uniformMoment p:ℂ) := by
  rw [uniformHerglotz_haar]
  have he : ∀ᵐ t : CirclePoint ∂circleProbability,
      toothKernel 0 (AddCircle.toCircle t:ℂ)*(uniformComplexWeight p (AddCircle.toCircle t:ℂ):ℂ)=(uniformWeight p t:ℂ) := by
    filter_upwards with t
    have hn : (AddCircle.toCircle t:ℂ)≠0 := by norm_num [Circle.coe_ne_zero]
    unfold toothKernel
    simp [hn,uniformComplexWeight,uniformWeight,uniformChord]
  rw [integral_congr_ae he,integral_complex_ofReal]
  rfl

theorem uniformHeightRatio_pos {p : ℝ} (hp : 0<p) {w : ℂ} (hw : ‖w‖<1) : 0<uniformHeightRatio p w := by
  have hw1 : w≠1 := by intro h; rw [h,norm_one] at hw; linarith
  have hH0 : uniformHerglotz p w≠0 := by intro e; have h := uniformHerglotz_positive_re hp hw; rw [e,Complex.zero_re] at h; linarith
  unfold uniformHeightRatio
  exact div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw1))) _) (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (norm_pos_iff.mpr hH0))

theorem actual_uniformMap_im {p : ℝ} (hp : 1<p) {z : ℂ} (hz : z∈upperHalfPlane) :
    (uniformToothMap p z).im=uniformSlope p*z.im+Real.log (uniformHeightRatio p (periodicExp z)) := by
  let w := periodicExp z
  have hw : ‖w‖<1 := periodicExp_norm_lt hz
  have hw1 : w≠1 := by intro h; rw [h,norm_one] at hw; linarith
  have hW : 0<‖1-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw1))
  have hH : uniformHerglotz p w≠0 := by intro h; have he := uniformHerglotz_positive_re (by linarith : 0<p) hw; rw [h,Complex.zero_re] at he; linarith
  unfold uniformToothMap uniformSlope uniformHeightRatio periodicRootLog
  rw [Real.log_div (Real.rpow_pos_of_pos hW _).ne' (mul_ne_zero (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne' (norm_ne_zero_iff.mpr hH)),
    Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne' (norm_ne_zero_iff.mpr hH),Real.log_rpow hW,Real.log_rpow (by norm_num : (0:ℝ)<2)]
  simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.log_re,zero_mul,mul_zero,zero_add,add_zero,sub_zero,mul_one,one_mul,div_one]
  ring

theorem actual_uniformMap_real_drift {p : ℝ} (hp : 1<p) (z : ℂ) :
    |(uniformToothMap p z).re-uniformSlope p*z.re|≤|uniformOffset p|+p*Real.pi+Real.pi := by
  let A := (1-periodicExp z/1).arg
  let C := (uniformHerglotz p (periodicExp z)).arg
  have hA : |A|≤Real.pi := Complex.abs_arg_le_pi _
  have hC : |C|≤Real.pi := Complex.abs_arg_le_pi _
  have he : (uniformToothMap p z).re-uniformSlope p*z.re=uniformOffset p-p*A+C := by
    unfold uniformToothMap uniformSlope uniformOffset periodicRootLog
    simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,
      Complex.I_re,Complex.I_im,Complex.log_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero,mul_one,one_mul]
    unfold A C
    ring
  rw [he]
  calc
    _≤|uniformOffset p-p*A|+|C| := abs_add_le _ _
    _≤(|uniformOffset p|+|p*A|)+|C| := add_le_add_left (abs_sub _ _) _
    _≤_ := by rw [abs_mul,abs_of_pos (by linarith : 0<p)]; nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : 0≤p)]

theorem actual_uniformHeight_continuousAt_zero {p : ℝ} (hp : 1<p) : ContinuousAt (uniformHeightRatio p) 0 := by
  have hH : ContinuousAt (uniformHerglotz p) 0 := (uniformHerglotz_hasDerivAt (by linarith : 0<p) (w:=0) (by norm_num)).continuousAt
  have hH0 : uniformHerglotz p 0≠0 := by rw [uniformHerglotz_zero]; exact_mod_cast (uniformMoment_positive (by linarith : 0<p)).ne'
  unfold uniformHeightRatio
  exact (((continuous_const.sub continuous_id).norm.rpow_const (fun _ => Or.inr (by linarith : 0≤p))).continuousAt).div
    (hH.norm.const_mul (2^p)) (mul_ne_zero (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne' (norm_ne_zero_iff.mpr hH0))

theorem actual_uniformHeight_upper_control {p : ℝ} (hp : 1<p) :
    ∃ Y K : ℝ, ∀ z : ℂ, Y<z.im → 0<z.im ∧
      |(uniformToothMap p z).im-uniformSlope p*z.im|≤K := by
  have h0 := uniformHeightRatio_pos (by linarith : 0<p) (w:=0) (by norm_num)
  have hc := (Real.continuousAt_log h0.ne').comp (f:=uniformHeightRatio p) (actual_uniformHeight_continuousAt_zero hp)
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp hc 1 (by norm_num)
  refine ⟨max 1 (-Real.log δ),|Real.log (uniformHeightRatio p 0)|+1,?_⟩
  intro z hz
  have hY : 0<z.im := lt_trans (by norm_num) ((le_max_left _ _).trans_lt hz)
  refine ⟨hY,?_⟩
  have hW : ‖periodicExp z‖<δ := by
    unfold periodicExp
    rw [Complex.norm_exp,Complex.mul_re]
    simp only [Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub]
    rw [←Real.exp_log hδ,Real.exp_lt_exp]
    linarith [(le_max_right (1:ℝ) (-Real.log δ)).trans_lt hz]
  have hB := hc (by simpa [dist_zero_right] using hW)
  rw [actual_uniformMap_im hp hY,add_sub_cancel_left]
  let x := Real.log (uniformHeightRatio p (periodicExp z))
  let y := Real.log (uniformHeightRatio p 0)
  have hxy : |x-y|<1 := by rw [Real.dist_eq] at hB; exact hB
  change |x|≤|y|+1
  calc
    _ = |(x-y)+y| := by ring_nf
    _ ≤ |x-y|+|y| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem actual_uniformHeightRatio_seam_limit {p : ℝ} (hp : 1<p) :
    Tendsto (uniformHeightRatio p) (𝓝[Metric.ball 0 1] 1) (𝓝 0) := by
  have hN : Tendsto (fun w : ℂ=>‖1-w‖^(p-1)) (𝓝[Metric.ball 0 1] 1) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ=>‖1-w‖^(p-1)) := (continuous_const.sub continuous_id).norm.rpow_const (fun _ => Or.inr (by linarith))
    have h := hc.continuousAt.continuousWithinAt (s:=Metric.ball (0:ℂ) 1) (x:=1)
    change Tendsto _ _ (𝓝 (‖(1:ℂ)-1‖^(p-1))) at h
    simpa [Real.zero_rpow (by linarith : p-1≠0)] using h
  have hR := (actual_uniformRootRatio_full_limit hp).norm.const_mul (2^p)
  have hD0 : (2:ℝ)^p*‖uniformRootRatioLimit p‖≠0 := mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne'
    (norm_ne_zero_iff.mpr (neg_ne_zero.mpr (by exact_mod_cast (actual_uniformBoundaryDerivative_positive hp).ne')))
  have hlim := hN.div hR hD0
  rw [zero_div] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw1 : w≠1 := by intro h; rw [h] at hw; have hn := mem_ball_zero_iff.mp hw; simp at hn
  have hW : ‖1-w‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hw1))
  change ‖1-w‖^(p-1)/(2^p*‖uniformHerglotz p w/(w-1)‖)=‖1-w‖^p/(2^p*‖uniformHerglotz p w‖)
  rw [norm_div,norm_sub_rev w 1,Real.rpow_sub_one hW]
  field_simp [hW]

theorem actual_uniformMap_endpoint_im_atBot {p : ℝ} (hp : 1<p) {t : ℝ} (hs : periodicExp (t:ℂ)=1) :
    Tendsto (fun z : ℂ => (uniformToothMap p z).im) (𝓝[upperHalfPlane] (t:ℂ)) atBot := by
  have h0 := (actual_uniformHeightRatio_seam_limit hp).comp (by simpa only [hs] using periodicExp_tendsto_disk (t:=t))
  have hpos : Tendsto (fun z : ℂ=> uniformHeightRatio p (periodicExp z)) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨h0,by filter_upwards [self_mem_nhdsWithin] with z hz; exact uniformHeightRatio_pos (by linarith : 0<p) (periodicExp_norm_lt hz)⟩
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hpos
  have hY : Tendsto (fun z : ℂ => uniformSlope p*z.im) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => uniformSlope p*z.im) := continuous_const.mul Complex.continuous_im
    have HH : Tendsto (fun z : ℂ => uniformSlope p*z.im) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (uniformSlope p*(t:ℂ).im)) := H.continuousAt.continuousWithinAt
    simpa using HH
  apply (hY.add_atBot hlog).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (actual_uniformMap_im hp hz).symm

end R552
