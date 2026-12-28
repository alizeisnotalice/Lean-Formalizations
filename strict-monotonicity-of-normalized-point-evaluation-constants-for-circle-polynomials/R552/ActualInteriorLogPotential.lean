module
public import R552.ActualToothCauchyAlgebra
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

/-- There is one intensity average per root, as follows directly from the
normalized product, exactly as in the source's S and analytic log potential. -/
def actualDiskLogPotential (n : ℕ) (p : StrictExponent) (w : ℂ) : ℂ :=
  Complex.log (1-w)-(∫ t : CirclePoint,Complex.log (1-w/(AddCircle.toCircle t:ℂ))*
    (normalizedExtremalWeight n p (AddCircle.toCircle t:ℂ):ℂ) ∂circleProbability)

theorem actual_normalizedWeight_mass (n : ℕ) (p : StrictExponent) :
    (∫ t : CirclePoint, (normalizedExtremalWeight n p (AddCircle.toCircle t:ℂ):ℂ)
      ∂circleProbability)=1 := by
  simp_rw [normalizedExtremalWeight_boundary,Complex.ofReal_div,integral_div,integral_complex_ofReal,
    actual_extremalDensity_integral]
  exact div_self (Complex.ofReal_ne_zero.mpr (inv_pos.mpr (circleEvaluation_positive (by linarith [p.2]))).ne')

theorem actual_normalizedWeight_sine_zero (n : ℕ) (p : StrictExponent) :
    (∫ t : CirclePoint,(Complex.I*((AddCircle.toCircle t:ℂ).im:ℂ))*
      (normalizedExtremalWeight n p (AddCircle.toCircle t:ℂ):ℂ) ∂circleProbability)=0 := by
  have he (t : CirclePoint) :
      (Complex.I*((AddCircle.toCircle t:ℂ).im:ℂ))*(normalizedExtremalWeight n p (AddCircle.toCircle t:ℂ):ℂ)=
      Complex.I*(((AddCircle.toCircle t:ℂ).im*extremalDensity n p t/circleMinimum n p:ℝ):ℂ) := by
    rw [normalizedExtremalWeight_boundary]
    simp only [Complex.ofReal_div,Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_complex_ofReal,integral_div,actual_extremal_sine_moment]
  simp

theorem actual_toothKernel_log_identity {w z : ℂ} (hz : ‖z‖=1) (hzw : z≠w) :
    (1-(z.re:ℂ))*toothKernel w z=(1-w)-(1-w)^2/(z-w)-Complex.I*(z.im:ℂ) := by
  have hne : z≠0 := fun h => by simp [h] at hz
  rw [unit_re_quot hz,unit_im_quot hz]
  unfold toothKernel
  field_simp [hne,sub_ne_zero.mpr hzw]
  ring

theorem actual_toothH_log_identity {n : ℕ} (p : StrictExponent) {w : ℂ} (hw : ‖w‖<1) :
    diskToothHerglotz n p w=(1-w)-(1-w)^2*(∫t : CirclePoint,
      (normalizedExtremalWeight n p (AddCircle.toCircle t:ℂ):ℂ)/((AddCircle.toCircle t:ℂ)-w)
      ∂circleProbability) := by
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let m (t : CirclePoint) : ℂ := normalizedExtremalWeight n p (z t)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu (t : CirclePoint) : ‖z t‖=1 := Circle.norm_coe _
  have hden (t : CirclePoint) : z t-w≠0 := by
    intro h; have H := hu t; rw [sub_eq_zero.mp h] at H; linarith
  have hm : Continuous m := Complex.continuous_ofReal.comp ((normalizedExtremalWeight_continuous n p).comp hz)
  have hI (f : CirclePoint→ℂ) (hf : Continuous f) : Integrable f circleProbability :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi1 := hI (fun t => (1-w)*m t) (continuous_const.mul hm)
  have hi2 := hI (fun t => (1-w)^2*(m t/(z t-w)))
    (continuous_const.mul (hm.div (hz.sub continuous_const) hden))
  have hi3 := hI (fun t => Complex.I*((z t).im:ℂ)*m t)
    ((continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hz))).mul hm)
  rw [toothWeight_haar_eq]
  have he (t : CirclePoint) :
      toothKernel w (z t)*(toothWeight n p (z t):ℂ)=
        (1-w)*m t-(1-w)^2*(m t/(z t-w))-Complex.I*((z t).im:ℂ)*m t := by
    unfold toothWeight m
    rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    rw [show toothKernel w (z t)*((1-((z t).re:ℂ))*(normalizedExtremalWeight n p (z t):ℂ))=
      ((1-((z t).re:ℂ))*toothKernel w (z t))*(normalizedExtremalWeight n p (z t):ℂ) by ring,
      actual_toothKernel_log_identity (hu t) (sub_ne_zero.mp (hden t))]
    ring
  change (∫ t,toothKernel w (z t)*(toothWeight n p (z t):ℂ) ∂circleProbability)=_
  simp_rw [he]
  have H1 := integral_sub (hi1.sub hi2) hi3
  have H2 := integral_sub hi1 hi2
  simp only [Pi.sub_apply] at H1 H2
  rw [H1,H2,integral_const_mul,integral_const_mul]
  change (1-w)*(∫t,m t ∂circleProbability)-(1-w)^2*(∫t,m t/(z t-w) ∂circleProbability)-
    (∫t,Complex.I*((z t).im:ℂ)*m t ∂circleProbability)=_
  rw [actual_normalizedWeight_mass,actual_normalizedWeight_sine_zero,mul_one,sub_zero]

theorem actualDiskLogPotential_deriv {n : ℕ} (p : StrictExponent) {w : ℂ} (hw : ‖w‖<1) :
    HasDerivAt (actualDiskLogPotential n p) (-diskToothHerglotz n p w/(1-w)^2) w := by
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let m (t : CirclePoint) : ℂ := normalizedExtremalWeight n p (z t)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu (t : CirclePoint) : ‖z t‖=1 := Circle.norm_coe _
  have hn (t : CirclePoint) : z t≠0 := by intro h; have H := hu t; simp [h] at H
  have hm : Continuous m := Complex.continuous_ofReal.comp ((normalizedExtremalWeight_continuous n p).comp hz)
  let ρ := (1-‖w‖)/2
  have hρ : 0<ρ := by dsimp [ρ]; linarith
  let J := Metric.ball w ρ
  have hJ : J∈𝓝 w := Metric.ball_mem_nhds _ hρ
  have hv (v : ℂ) (hv : v∈J) : ‖v‖<1-ρ := by
    have h := norm_add_le (v-w) w
    rw [sub_add_cancel] at h
    have ht := Metric.mem_ball.mp hv
    rw [dist_eq_norm] at ht
    dsimp [ρ] at ht ⊢
    linarith
  have hslit (v : ℂ) (hv' : v∈J) (t : CirclePoint) : 1-v/z t∈Complex.slitPlane := by
    apply Or.inl
    simp only [Complex.sub_re,Complex.one_re]
    apply sub_pos.mpr
    have h := Complex.re_le_norm (v/z t)
    rw [norm_div,hu,div_one] at h
    linarith [h,hv v hv']
  have hden (v : ℂ) (hv' : v∈J) (t : CirclePoint) : ρ<‖z t-v‖ := by
    have H := norm_sub_norm_le (z t) v
    rw [hu] at H
    linarith [hv v hv']
  let f (v : ℂ) (t : CirclePoint) := Complex.log (1-v/z t)*m t
  let g (v : ℂ) (t : CirclePoint) := (-1/(z t-v))*m t
  have hf (v : ℂ) (hv : v∈J) : Continuous (f v) := by
    have hlin : Continuous (fun t : CirclePoint => 1-v/z t) := continuous_const.sub (continuous_const.div hz hn)
    exact (hlin.clog (fun t => hslit v hv t)).mul hm
  have hg (v : ℂ) (hv' : v∈J) : Continuous (g v) :=
    (continuous_const.div (hz.sub continuous_const) (fun t => norm_pos_iff.mp (hρ.trans (hden v hv' t)))).mul hm
  have hww : w∈J := Metric.mem_ball_self hρ
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hm.norm.continuousOn
  have hbound : ∀ᵐ t ∂circleProbability,∀ v∈J,‖g v t‖≤(|C|+1)/ρ := by
    apply ae_of_all
    intro t v hv'
    unfold g
    rw [norm_mul,norm_div,norm_neg,norm_one,one_div,mul_comm,←div_eq_mul_inv]
    calc _≤(|C|+1)/‖z t-v‖ := div_le_div_of_nonneg_right
           ((hC ⟨t,mem_univ _,rfl⟩).trans ((le_abs_self C).trans (by linarith))) (norm_nonneg _)
      _≤(|C|+1)/ρ := div_le_div_of_nonneg_left (by positivity) hρ (hden v hv' t).le
  have hd (t : CirclePoint) (v : ℂ) (hv' : v∈J) : HasDerivAt (fun v => f v t) (g v t) v := by
    have hl := (hasDerivAt_const v (1:ℂ)).sub ((hasDerivAt_id v).div_const (z t))
    have H := ((Complex.hasDerivAt_log (hslit v hv' t)).comp v hl).mul_const (m t)
    convert H using 1
    · rfl
    unfold g
    field_simp [hn t, norm_pos_iff.mp (hρ.trans (hden v hv' t))]
    ring
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=circleProbability)
    (F:=f) (F':=g) (bound:=fun _ => (|C|+1)/ρ) hJ
    (Filter.Eventually.mono (show ∀ᶠ v in 𝓝 w,v∈J from hJ) (fun v hv' => (hf v hv').aestronglyMeasurable))
    ((hf w hww).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg w hww).aestronglyMeasurable hbound (integrable_const _)
    (ae_of_all _ fun t v hv' => hd t v hv')).2
  have hs : 1-w∈Complex.slitPlane := Or.inl (by
    simp only [Complex.sub_re,Complex.one_re]; exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hw))
  have H0 := (Complex.hasDerivAt_log hs).comp w ((hasDerivAt_const w (1:ℂ)).sub (hasDerivAt_id w))
  have H1 := H0.sub H
  unfold actualDiskLogPotential
  convert H1 using 1
  · rfl
  rw [actual_toothH_log_identity p hw]
  have hgEq (t : CirclePoint) : g w t= -(m t/(z t-w)) := by unfold g; ring
  have hgInt : (∫ t,g w t ∂circleProbability)= -(∫ t,m t/(z t-w) ∂circleProbability) := by
    simp_rw [hgEq]
    rw [integral_neg]
  change -((1-w)-(1-w)^2*(∫ t,m t/(z t-w) ∂circleProbability))/(1-w)^2=
    (1-w)⁻¹*(0-1)-(∫ t,g w t ∂circleProbability)
  rw [hgInt]
  field_simp [Complex.slitPlane_ne_zero hs]
  ring

end R552
