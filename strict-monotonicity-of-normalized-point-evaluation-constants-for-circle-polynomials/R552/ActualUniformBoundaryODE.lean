module
public import R552.ActualUniformBoundary
public import R552.ActualToothBoundaryLimit
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_uniformBoundaryValue_limit {p : ℝ} (hp : 1<p) {s : ℂ} (hs : ‖s‖=1) :
    Tendsto (uniformHerglotz p) (𝓝[Metric.ball 0 1] s) (𝓝 (uniformBoundaryValue p s)) := by
  obtain ⟨L,hL⟩ := uniformComplexWeight_lipschitz hp
  have hC := radialHerglotzRegularized_continuous (uniformComplexWeight_continuous (by linarith : 0<p)) hL
  have hs0 : s≠0 := by intro he; rw [he,norm_zero] at hs; norm_num at hs
  have hq : ((1:ℝ),s)∈radialParameterSet := ⟨by norm_num,mem_sphere_zero_iff_norm.mpr hs⟩
  have hparam : Tendsto radialParameters (𝓝[Metric.ball 0 1] s) (𝓝[radialParameterSet] ((1:ℝ),s)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · rw [←radialParameters_unit hs]
      exact (radialParameters_continuousAt hs0).continuousWithinAt
    · have hl : ∀ᶠ w : ℂ in 𝓝[Metric.ball 0 1] s, 1/2<‖w‖ :=
        (continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (Ioi_mem_nhds (show (1/2:ℝ)<‖s‖ by rw [hs]; norm_num))
      filter_upwards [hl,self_mem_nhdsWithin] with w hlow hw
      exact radialParameters_mem hlow.le (mem_ball_zero_iff.mp hw).le
  have h := (hC ((1:ℝ),s) hq).tendsto.comp hparam
  apply h.congr'
  have hl : ∀ᶠ w : ℂ in 𝓝[Metric.ball 0 1] s, 1/2<‖w‖ :=
    (continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (show (1/2:ℝ)<‖s‖ by rw [hs]; norm_num))
  filter_upwards [hl,self_mem_nhdsWithin] with w hlo hw
  have hhi := mem_ball_zero_iff.mp hw
  have hwp : 0<‖w‖ := by linarith
  have hpC : (‖w‖:ℂ)≠0 := by exact_mod_cast hwp.ne'
  have hu : ‖w/(‖w‖:ℂ)‖=1 := by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hwp,div_self hwp.ne']
  change radialHerglotzRegularized (uniformComplexWeight p) (‖w‖,w/(‖w‖:ℂ))=uniformHerglotz p w
  rw [actual_uniform_radialRegularized_inside hp hlo.le hhi hu]
  congr 1
  field_simp

theorem actual_uniformBoundaryValue_continuous {p : ℝ} (hp : 1<p) :
    ContinuousOn (uniformBoundaryValue p) (Metric.sphere 0 1) := by
  obtain ⟨L,hL⟩ := uniformComplexWeight_lipschitz hp
  apply (radialHerglotzRegularized_continuous (uniformComplexWeight_continuous (by linarith : 0<p)) hL).comp
    (continuous_const.prodMk continuous_id).continuousOn
  intro s hs
  exact ⟨by norm_num,hs⟩

theorem actual_uniformWeight_even (p : ℝ) (t : CirclePoint) :
    uniformComplexWeight p (AddCircle.toCircle (-t):ℂ)=uniformComplexWeight p (AddCircle.toCircle t:ℂ) := by
  unfold uniformComplexWeight
  rw [AddCircle.toCircle_neg,Circle.coe_inv_eq_conj,show 1-conj (AddCircle.toCircle t:ℂ)=conj (1-(AddCircle.toCircle t:ℂ)) by simp,Complex.norm_conj]

theorem actual_uniformHerglotz_conj (p : ℝ) (w : ℂ) :
    uniformHerglotz p (conj w)=conj (uniformHerglotz p w) := by
  rw [uniformHerglotz_haar,uniformHerglotz_haar,←integral_conj]
  let f (t : CirclePoint) := toothKernel (conj w) (AddCircle.toCircle t:ℂ)*
    (uniformComplexWeight p (AddCircle.toCircle t:ℂ):ℂ)
  have he (t : CirclePoint) : f (-t)=conj (toothKernel w (AddCircle.toCircle t:ℂ)*
      (uniformComplexWeight p (AddCircle.toCircle t:ℂ):ℂ)) := by
    unfold f
    rw [actual_uniformWeight_even p,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
    simp [toothKernel,map_mul,_root_.map_div,map_add,map_sub]
  letI : Measure.IsAddHaarMeasure circleProbability := inferInstanceAs (Measure.IsAddHaarMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  letI : Measure.IsNegInvariant circleProbability := inferInstanceAs (Measure.IsNegInvariant
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have hi := (Measure.measurePreserving_neg circleProbability).integral_comp
    (Homeomorph.neg CirclePoint).measurableEmbedding f
  simp_rw [he] at hi
  exact hi.symm


theorem uniformComplexWeight_one {p : ℝ} (hp : 0<p) : uniformComplexWeight p 1=0 := by
  simp [uniformComplexWeight,Real.zero_rpow hp.ne']

theorem actual_uniform_seam_zero {p : ℝ} (hp : 1<p) : uniformHerglotz p 1=0 := by
  have he := actual_uniformHerglotz_conj p 1
  rw [map_one] at he
  have him : (uniformHerglotz p 1).im=0 := by
    have h := congrArg Complex.im he
    rw [Complex.conj_im] at h
    linarith
  have hb := actual_uniform_radialRegularized_boundary_zero_weight hp (u:=1) norm_one
    (uniformComplexWeight_one (by linarith : 0<p))
  have hr := actual_uniform_radialRegularized_boundary_re hp (u:=1) norm_one
  rw [hb,uniformComplexWeight_one (by linarith : 0<p)] at hr
  exact Complex.ext (by simpa using hr) (by simpa using him)

theorem actual_uniformBoundaryValue_seam {p : ℝ} (hp : 1<p) : uniformBoundaryValue p 1=0 := by
  unfold uniformBoundaryValue
  rw [actual_uniform_radialRegularized_boundary_zero_weight hp norm_one
    (uniformComplexWeight_one (by linarith : 0<p)),actual_uniform_seam_zero hp]

theorem actual_uniform_seam_product_integrable {p : ℝ} (hp : 1<p) :
    Integrable (fun t : CirclePoint => toothKernel 1 (AddCircle.toCircle t:ℂ)*
      (uniformWeight p t:ℂ)) circleProbability := by
  obtain ⟨L,hL⟩ := uniformComplexWeight_lipschitz hp
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let f (t : CirclePoint) := toothKernel 1 (z t)*(uniformWeight p t:ℂ)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hf : AEStronglyMeasurable f circleProbability :=
    (((hz.add continuous_const).measurable.div (hz.sub continuous_const).measurable).mul
      (Complex.continuous_ofReal.comp (uniformWeight_continuous (by linarith : 0<p))).measurable).aestronglyMeasurable
  apply (integrable_const (4*(L:ℝ))).mono' hf
  filter_upwards [actual_circle_ae_ne (s:=1) norm_one] with t ht
  have H := regularizedKernel_bound hL
    (q:=((1:ℝ),1)) (show ((1:ℝ),(1:ℂ))∈radialParameterSet from ⟨by norm_num,mem_sphere_zero_iff_norm.mpr norm_one⟩)
    (Circle.norm_coe (AddCircle.toCircle t)) ht
  change ‖toothKernel 1 (z t)*((uniformComplexWeight p (1*z t)-uniformComplexWeight p 1:ℝ):ℂ)‖≤4*(L:ℝ) at H
  rw [one_mul,uniformComplexWeight_one (by linarith : 0<p),sub_zero] at H
  exact H

theorem actual_uniform_product_integral {p : ℝ} (hp : 1<p) {w : ℂ} (hw : ‖w‖<1) :
    (∫ t : CirclePoint,toothKernel w (AddCircle.toCircle t:ℂ)*toothKernel 1 (AddCircle.toCircle t:ℂ)*
        (uniformWeight p t:ℂ) ∂circleProbability)=
      (uniformMoment p:ℂ)+toothKernel 1 w*uniformHerglotz p w := by
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let V (t : CirclePoint) : ℂ := uniformWeight p t
  have hV : Integrable V circleProbability :=
    (Complex.continuous_ofReal.comp (uniformWeight_continuous (by linarith : 0<p))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hKw : Integrable (fun t => toothKernel w (z t)*V t) circleProbability :=
    ((actual_toothKernel_inside_continuous hw).mul
      (Complex.continuous_ofReal.comp (uniformWeight_continuous (by linarith : 0<p)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hKs : Integrable (fun t => toothKernel 1 (z t)*V t) circleProbability := actual_uniform_seam_product_integrable hp
  have he : ∀ᵐ t ∂circleProbability,
      toothKernel w (z t)*toothKernel 1 (z t)*V t=
        V t+toothKernel 1 w*(toothKernel w (z t)*V t-toothKernel 1 (z t)*V t) := by
    filter_upwards [actual_circle_ae_ne (s:=1) norm_one] with t ht
    have hzw : z t≠w := fun h => by have h' := congrArg norm h; rw [show ‖z t‖=1 from Circle.norm_coe _] at h'; linarith
    have hws : w≠1 := fun h => by rw [h,norm_one] at hw; linarith
    rw [toothKernel_product_identity ht hzw hws]
    ring
  change (∫ t,toothKernel w (z t)*toothKernel 1 (z t)*V t ∂circleProbability)=_
  rw [integral_congr_ae he]
  have hi : Integrable (fun t => toothKernel 1 w*(toothKernel w (z t)*V t-toothKernel 1 (z t)*V t)) circleProbability := (hKw.sub hKs).const_mul _
  rw [integral_add hV hi,integral_const_mul,integral_sub hKw hKs]
  change (∫ t,(uniformWeight p t:ℂ) ∂circleProbability)+toothKernel 1 w*
        ((∫ t,toothKernel w (z t)*(uniformComplexWeight p (z t):ℂ) ∂circleProbability)-
         (∫ t,toothKernel 1 (z t)*(uniformComplexWeight p (z t):ℂ) ∂circleProbability))=_
  rw [integral_complex_ofReal,←uniformHerglotz_haar,←uniformHerglotz_haar,actual_uniform_seam_zero hp,sub_zero]
  rfl

theorem actual_uniform_Herglotz_ODE {p : ℝ} (hp : 1<p) {w : ℂ} (hw : ‖w‖<1) :
    w*deriv (uniformHerglotz p) w=(p/2:ℝ)*(toothKernel 1 w*uniformHerglotz p w+(uniformMoment p:ℂ)) := by
  rw [actual_uniform_Herglotz_ibp hp hw,actual_circleAverage_haar]
  change (p/2:ℝ)*(∫ t : CirclePoint,toothKernel w (AddCircle.toCircle t:ℂ)*toothKernel 1 (AddCircle.toCircle t:ℂ)*(uniformWeight p t:ℂ) ∂circleProbability)=_
  rw [actual_uniform_product_integral hp hw,add_comm]


end R552
