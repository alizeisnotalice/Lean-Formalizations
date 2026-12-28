module
public import R552.ActualUniformStrip
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem uniformHerglotz_real {p ρ : ℝ} (hρ0 : 0<ρ) (hρ1 : ρ<1) (hp : 0<p) :
    uniformHerglotz p (ρ:ℂ)=(uniformMoment p*uniformRadiusR p ρ:ℝ) := by
  have hH := actual_uniformHerglotz_conj p (ρ:ℂ)
  rw [Complex.conj_ofReal] at hH
  have him : (uniformHerglotz p (ρ:ℂ)).im=0 := by
    have h := congrArg Complex.im hH
    rw [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rw [uniformHerglotz_haar,Complex.ofReal_re]
    let f (t : CirclePoint) := toothKernel (ρ:ℂ) (AddCircle.toCircle t:ℂ)*(uniformWeight p t:ℂ)
    have hw : ‖(ρ:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ0]; exact hρ1
    have hf : Continuous f := (actual_toothKernel_inside_continuous hw).mul (Complex.continuous_ofReal.comp (uniformWeight_continuous hp))
    change RCLike.re (∫ t,f t ∂circleProbability)=_
    rw [←integral_re (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have he (t : CirclePoint) : (f t).re=uniformWeight p t*uniformPoisson ρ t := by simp [f,uniformPoisson,Complex.mul_re,mul_comm]
    change (∫ t,(f t).re ∂circleProbability)=_
    simp_rw [he]
    unfold uniformRadiusR
    field_simp [(uniformMoment_positive hp).ne']
  · simpa using him

theorem periodicExp_imaginary (η : ℝ) : periodicExp ((η:ℂ)*Complex.I)=(Real.exp (-η):ℂ) := by
  unfold periodicExp
  rw [show (η:ℂ)*Complex.I*Complex.I= -(η:ℂ) by rw [mul_assoc,←pow_two,Complex.I_sq]; ring,←Complex.ofReal_neg,Complex.ofReal_exp]

theorem uniformHerglotz_height {p : ℝ} (hp : 0<p) {η : ℝ} (hη : 0<η) :
    uniformHerglotz p (periodicExp (((2*Real.pi*η:ℝ):ℂ)*Complex.I))=(uniformMoment p*uniformHeightR p η:ℝ) := by
  rw [periodicExp_imaginary]
  unfold uniformHeightR
  rw [show -(2*Real.pi*η)= -2*Real.pi*η by ring]
  exact uniformHerglotz_real (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])) hp

theorem actual_uniformHeightR_range {p η : ℝ} (hp : 0<p) (hη : 0<η) :
    0<uniformHeightR p η ∧ uniformHeightR p η<1 :=
  uniformRadiusR_range hp (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))

theorem uniformRadiusR_limit_at_one {p : ℝ} (hp : 1<p) :
    Tendsto (uniformRadiusR p) (𝓝[<] 1) (𝓝 0) := by
  have h := actual_uniformBoundaryValue_limit hp (s:=1) norm_one
  rw [actual_uniformBoundaryValue_seam hp] at h
  have ht : Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[<] 1) (𝓝[Metric.ball 0 1] (1:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using Complex.continuous_ofReal.continuousAt (x:=1) |>.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
    exact mem_ball_zero_iff.mpr (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]; exact hr.2)
  have H := (Complex.continuous_re.tendsto _ |>.comp (h.comp ht)).div_const (uniformMoment p)
  simp only [Complex.zero_re,zero_div] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
  change (uniformHerglotz p (r:ℂ)).re/uniformMoment p=uniformRadiusR p r
  rw [uniformHerglotz_real hr.1 hr.2 (by linarith : 0<p),Complex.ofReal_re,mul_div_cancel_left₀ _ (uniformMoment_positive (by linarith : 0<p)).ne']

theorem uniformRadiusR_limit_at_zero {p : ℝ} (hp : 1<p) :
    Tendsto (uniformRadiusR p) (𝓝[>] 0) (𝓝 1) := by
  have hh := (uniformHerglotz_hasDerivAt (by linarith : 0<p) (w:=0) (by norm_num)).continuousAt.tendsto
  rw [uniformHerglotz_zero] at hh
  have ht : Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    simpa using Complex.continuous_ofReal.continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds
  have H := (Complex.continuous_re.tendsto _ |>.comp (hh.comp ht)).div_const (uniformMoment p)
  simp only [Complex.ofReal_re,div_self (uniformMoment_positive (by linarith : 0<p)).ne'] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with r hr
  change (uniformHerglotz p (r:ℂ)).re/uniformMoment p=uniformRadiusR p r
  rw [uniformHerglotz_real hr.1 hr.2 (by linarith : 0<p),Complex.ofReal_re,mul_div_cancel_left₀ _ (uniformMoment_positive (by linarith : 0<p)).ne']

theorem uniformHeightR_limit_at_zero {p : ℝ} (hp : 1<p) :
    Tendsto (uniformHeightR p) (𝓝[>] 0) (𝓝 0) := by
  apply (uniformRadiusR_limit_at_one hp).comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have H : Continuous (fun η : ℝ => Real.exp (-2*Real.pi*η)) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    simpa using H.continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos,show 0<η from hη])

theorem uniformHeightR_limit_atTop {p : ℝ} (hp : 1<p) :
    Tendsto (uniformHeightR p) atTop (𝓝 1) := by
  apply (uniformRadiusR_limit_at_zero hp).comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos] : -2*Real.pi<0))
  · exact Eventually.of_forall fun η=>Real.exp_pos _

end R552
