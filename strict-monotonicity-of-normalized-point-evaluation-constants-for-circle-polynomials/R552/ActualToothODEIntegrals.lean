module
public import R552.ActualToothIntegrationByParts
public import R552.ActualCircleAngularMoment
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate Interval

theorem actual_toothWeight_mass {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    (1+(n:ℝ)*p/2)*(∫ t : CirclePoint,toothWeight n p (AddCircle.toCircle t:ℂ) ∂circleProbability)=1 := by
  let P := extremalPolynomial n p
  let M := circleMinimum n p
  have hM : 0<M := inv_pos.mpr (circleEvaluation_positive (by linarith [p.2]))
  have hc : (2*Real.pi)≠0 := by positivity
  rw [←actual_circleAverage_haar (toothWeight n p),Real.circleAverage_def]
  have h1 : Real.circleAverage (fun z => ‖P.eval z‖^(p:ℝ)) 0 1=M := by
    rw [actual_circleAverage_haar]
    have he (t : CirclePoint) : P.eval (AddCircle.toCircle t:ℂ)=coeffBoundary (normalizedExtremizer n p) t := by
      exact coeffPolynomial_eval _ _
    simp_rw [he]
    exact normalizedExtremizer_minimum p
  rw [Real.circleAverage_def] at h1
  simp only [circleMap,Complex.ofReal_one,one_mul,zero_add,smul_eq_mul] at h1
  change (2*Real.pi)⁻¹*(∫ t in 0..2*Real.pi,angularPower p P t)=M at h1
  have h := actual_angularMoment hn p
  change (1+(n:ℝ)*p/2)*(∫ t in 0..2*Real.pi,(1-Real.cos t)*angularPower p P t)=
    ∫ t in 0..2*Real.pi,angularPower p P t at h
  have he (t : ℝ) : toothWeight n p (circleMap 0 1 t)=(1-Real.cos t)*angularPower p P t/M := by
    unfold toothWeight normalizedExtremalWeight angularPower
    simp [circleMap,Complex.exp_mul_I,P,M,Complex.cos_ofReal_re]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_div,smul_eq_mul]
  field_simp [hM.ne',hc] at h1
  calc _ = ((1+(n:ℝ)*p/2)*(∫ t in 0..2*Real.pi,(1-Real.cos t)*angularPower p P t))/(2*Real.pi*M) := by ring
    _=1 := by rw [h,h1]; field_simp [hM.ne',hc]

theorem actual_toothKernel_inside_continuous {w : ℂ} (hw : ‖w‖<1) :
    Continuous (fun t : CirclePoint => toothKernel w (AddCircle.toCircle t:ℂ)) := by
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  exact (hz.add continuous_const).div (hz.sub continuous_const) fun t => sub_ne_zero.mpr fun h => by
    have h' := congrArg norm h
    change ‖z t‖=‖w‖ at h'
    rw [show ‖z t‖=1 from Circle.norm_coe _] at h'
    linarith

theorem actual_toothKernel_root_weight_integrable {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) :
    Integrable (fun t : CirclePoint => toothKernel s (AddCircle.toCircle t:ℂ)*
      (toothWeight n p (AddCircle.toCircle t:ℂ):ℂ)) circleProbability := by
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let M := circleMinimum n p
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hD : Continuous (extremalDensity n p) :=
    (coeffBoundary_continuous.comp (continuous_const.prodMk continuous_id)).norm.rpow_const
      (fun _ => Or.inr (by linarith [p.2]))
  change Integrable (fun t => toothKernel s (z t)*(toothWeight n p (z t):ℂ)) circleProbability
  rcases hs with rfl|hs
  · have he (t : CirclePoint) : toothKernel 1 (z t)*(toothWeight n p (z t):ℂ)=
      -Complex.I*((z t).im:ℂ)*(extremalDensity n p t:ℂ)/(M:ℂ) := by
      have hh := toothKernel_one_weight (Circle.norm_coe (AddCircle.toCircle t))
      unfold toothWeight
      rw [normalizedExtremalWeight_boundary]
      push_cast
      calc _=(-Complex.I)*(Complex.I*toothKernel 1 (z t)*(1-((z t).re:ℂ)))*
        (extremalDensity n p t:ℂ)/(M:ℂ) := by ring_nf; simp [Complex.I_sq,M]
        _=_ := by rw [hh]
    simp_rw [he]
    exact ((((continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hz))).mul
      (Complex.continuous_ofReal.comp hD)).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  · have he (t : CirclePoint) : toothKernel s (z t)*(toothWeight n p (z t):ℂ)=
      ((1-((z t).re:ℂ))/(M:ℂ))*((extremalDensity n p t:ℂ)*toothKernel s (z t)) := by
      unfold toothWeight
      rw [normalizedExtremalWeight_boundary]
      push_cast
      ring
    simp_rw [he]
    let g (t : CirclePoint) : ℂ := (1-((z t).re:ℂ))/(M:ℂ)
    have cg : Continuous g := (continuous_const.sub (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hz))).div_const _
    obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image cg.norm.continuousOn
    exact (actual_rootHerglotz_weighted_integrable p hs).bdd_mul cg.measurable.aestronglyMeasurable
      (ae_of_all _ fun t => hC ⟨t,mem_univ _,rfl⟩)

theorem actual_toothKernel_product_integral {n : ℕ} (p : StrictExponent) {w s : ℂ}
    (hw : ‖w‖<1) (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) :
    (∫ t : CirclePoint,toothKernel w (AddCircle.toCircle t:ℂ)*toothKernel s (AddCircle.toCircle t:ℂ)*
        (toothWeight n p (AddCircle.toCircle t:ℂ):ℂ) ∂circleProbability)=
      (∫ t : CirclePoint,(toothWeight n p (AddCircle.toCircle t:ℂ):ℂ) ∂circleProbability)+
      toothKernel s w*diskToothHerglotz n p w := by
  have hsu : ‖s‖=1 := hs.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let V (t : CirclePoint) : ℂ := toothWeight n p (z t)
  have hV : Integrable V circleProbability :=
    ((Complex.continuous_ofReal.comp (toothWeight_continuous n p)).comp
      (continuous_induced_dom.comp AddCircle.continuous_toCircle)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hKw : Integrable (fun t => toothKernel w (z t)*V t) circleProbability :=
    ((actual_toothKernel_inside_continuous hw).mul
      ((Complex.continuous_ofReal.comp (toothWeight_continuous n p)).comp
      (continuous_induced_dom.comp AddCircle.continuous_toCircle))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hKs : Integrable (fun t => toothKernel s (z t)*V t) circleProbability :=
    actual_toothKernel_root_weight_integrable p hs
  have hszero : diskToothHerglotz n p s=0 := hs.elim (fun h => by rw [h]; exact actual_tooth_seam_zero n p)
    (actual_tooth_root_zero p)
  have he (t : CirclePoint) :
      toothKernel w (z t)*toothKernel s (z t)*V t=
        V t+toothKernel s w*(toothKernel w (z t)*V t-toothKernel s (z t)*V t) := by
    by_cases ht : z t=s
    · have hzero : V t=0 := by
        rcases hs with h|hs
        · simp [V,ht,h,toothWeight]
        · simp [V,ht,toothWeight,normalizedExtremalWeight,
            show (extremalPolynomial n p).eval s=0 from (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp hs,
            Real.zero_rpow (show (p:ℝ)≠0 by linarith [p.2])]
      simp [hzero]
    · have hzw : z t≠w := fun h => by have h' := congrArg norm h; rw [show ‖z t‖=1 from Circle.norm_coe _] at h'; linarith
      have hws : w≠s := fun h => by rw [h,hsu] at hw; linarith
      rw [toothKernel_product_identity ht hzw hws]
      ring
  change (∫ t,toothKernel w (z t)*toothKernel s (z t)*V t ∂circleProbability)=_
  simp_rw [he]
  have hi : Integrable (fun t => toothKernel s w*(toothKernel w (z t)*V t-toothKernel s (z t)*V t)) circleProbability := (hKw.sub hKs).const_mul _
  rw [integral_add hV hi,integral_const_mul,integral_sub hKw hKs,
    ←toothWeight_haar_eq,←toothWeight_haar_eq,hszero,sub_zero]

end R552
