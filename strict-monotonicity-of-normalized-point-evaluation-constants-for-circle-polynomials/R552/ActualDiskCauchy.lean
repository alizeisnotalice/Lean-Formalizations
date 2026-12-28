module
public import R552.ActualDiskAnalyticPower
public import R552.ActualCircleGeometry
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

/-- Full actual disk normalized density. -/
def diskBoundaryDensity (α : Multiset ℂ) (p r I : ℝ) (w : ℂ) : ℝ :=
    ‖diskAnalyticPower α p r w‖^2/I

def diskBoundaryHerglotz (α : Multiset ℂ) (p r I : ℝ) (w : ℂ) : ℂ :=
    Real.circleAverage (fun z => herglotzRieszKernel 0 w z*(diskBoundaryDensity α p r I z:ℂ)) 0 1

def diskCauchyTransform (α : Multiset ℂ) (p r I : ℝ) (w : ℂ) : ℂ :=
    (1+diskBoundaryHerglotz α p r I w)/2

def diskTheta (α : Multiset ℂ) (p r I : ℝ) (w : ℂ) : ℂ :=
    1-(diskCauchyTransform α p r I w)⁻¹

theorem diskBoundaryDensity_continuousOn (α : Multiset ℂ) (p r I : ℝ)
    (hα : ∀ t∈α,‖t‖<1) (hr0 : 0<r) (hr1 : r<1) :
    ContinuousOn (diskBoundaryDensity α p r I) (Metric.closedBall 0 1) := by
  apply ContinuousOn.div_const
  apply ContinuousOn.pow
  apply ContinuousOn.norm
  intro w hw
  have hnorm : ‖w‖≤1 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hw
  exact (diskAnalyticPower_analyticAt α p r
    (fun t ht => (mul_le_of_le_one_right (norm_nonneg _) hnorm).trans_lt (hα t ht))
    (by rw [abs_of_pos hr0]; exact (mul_le_of_le_one_right hr0.le hnorm).trans_lt hr1)).continuousAt.continuousWithinAt

theorem diskBoundaryDensity_pos (α : Multiset ℂ) (p r I : ℝ) (hI : 0<I) (w : ℂ) :
    0<diskBoundaryDensity α p r I w :=
  div_pos (sq_pos_of_pos (norm_pos_iff.mpr (diskAnalyticPower_ne_zero α p r w))) hI

theorem diskBoundaryDensity_probability {n : ℕ} {α : Multiset ℂ} {p r : ℝ}
    {A : Polynomial ℂ} (hcard : α.card=n) (hα : ∀t∈α,‖t‖<1)
    (hfac : ∀w : ℂ,A.eval w=(α.map fun t => 1-conj t*w).prod)
    (hp : 0<p) (hr0 : 0<r) (hr1 : r<1)
    (hA : diskWeightedObjective n p r A=diskWeightedMinimum n p r) :
    (∫ t : CirclePoint,diskBoundaryDensity α p r (diskWeightedMinimum n p r) (AddCircle.toCircle t:ℂ) ∂circleProbability)=1 := by
  have hpos : 0<diskWeightedMinimum n p r := inv_pos.mpr (mul_pos (by nlinarith) (pointEvaluation_pos hp _))
  have he (t : CirclePoint) : diskBoundaryDensity α p r (diskWeightedMinimum n p r) (AddCircle.toCircle t:ℂ)=
    (‖A.eval (AddCircle.toCircle t:ℂ)‖^p/‖1-(r:ℂ)*(AddCircle.toCircle t:ℂ)‖^((n:ℝ)*p+2))/diskWeightedMinimum n p r := by
    unfold diskBoundaryDensity
    have ht : ‖(AddCircle.toCircle t:ℂ)‖=1 := Circle.norm_coe _
    rw [diskAnalyticPower_norm_sq α p r hcard hfac (fun u hu=>by rw[ht,mul_one];exact hα u hu) (by rw[ht,mul_one,abs_of_pos hr0];exact hr1),
      show 2+(n:ℝ)*p=(n:ℝ)*p+2 by ring]
  simp_rw [he]
  rw [integral_div,←diskWeightedObjective,hA,div_self hpos.ne']

theorem diskBoundaryHerglotz_analytic (α : Multiset ℂ) (p r I : ℝ)
    (hα : ∀ t∈α,‖t‖<1) (hr0 : 0<r) (hr1 : r<1) :
    AnalyticOnNhd ℂ (diskBoundaryHerglotz α p r I) (Metric.sphere 0 1)ᶜ := by
  have hc := (diskBoundaryDensity_continuousOn α p r I hα hr0 hr1).mono Metric.sphere_subset_closedBall
  have hcont : ContinuousOn (fun w => (diskBoundaryDensity α p r I w:ℂ)) (Metric.sphere 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn hc
  change AnalyticOnNhd ℂ (fun w=>Real.circleAverage (fun z=>herglotzRieszKernel 0 w z*(diskBoundaryDensity α p r I z:ℂ)) 0 1) (Metric.sphere 0 1)ᶜ
  simpa only [smul_eq_mul,abs_one] using
    (analyticOnNhd_circleAverage_herglotzRieszKernel_smul (hcont.circleIntegrable (by norm_num)))

theorem diskCauchyTransform_re_gt_half (α : Multiset ℂ) (p r I : ℝ) (hI : 0<I)
    (hα : ∀ t∈α,‖t‖<1) (hr0 : 0<r) (hr1 : r<1) {w : ℂ} (hw : ‖w‖<1) :
    1/2<(diskCauchyTransform α p r I w).re := by
  let z (x : CirclePoint) : ℂ := AddCircle.toCircle x
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu (x : CirclePoint) : ‖z x‖=1 := Circle.norm_coe _
  have hden (x : CirclePoint) : z x-w≠0 := sub_ne_zero.mpr (fun h => by have H := hu x; rw [h] at H; linarith)
  have hK : Continuous (fun x => herglotzRieszKernel 0 w (z x)) := by
    simp only [herglotzRieszKernel_def,sub_zero]
    exact Continuous.div (f:=fun x=>z x+w) (g:=fun x=>z x-w) (hz.add continuous_const) (hz.sub continuous_const) hden
  have hD : Continuous (fun x => diskBoundaryDensity α p r I (z x)) := by
    apply (diskBoundaryDensity_continuousOn α p r I hα hr0 hr1).comp_continuous hz
    intro x
    simpa [Metric.mem_closedBall,dist_eq_norm,hu]
  let f (x : CirclePoint) := herglotzRieszKernel 0 w (z x)*(diskBoundaryDensity α p r I (z x):ℂ)
  have hf : Continuous f := hK.mul (Complex.continuous_ofReal.comp hD)
  have hpos (x : CirclePoint) : 0<(f x).re := by
    have he : (f x).re=poissonKernel 0 w (z x)*diskBoundaryDensity α p r I (z x) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      simp [f,Complex.mul_re]
    rw [he,poissonKernel_def,sub_zero,sub_zero,hu]
    exact mul_pos (div_pos (by nlinarith [norm_nonneg w]) (sq_pos_of_pos (norm_pos_iff.mpr (hden x))))
      (diskBoundaryDensity_pos α p r I hI _)
  letI : Measure.IsOpenPosMeasure circleProbability := inferInstanceAs (Measure.IsOpenPosMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have hi := (Complex.continuous_re.comp hf).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ:=circleProbability) (HasCompactSupport.of_compactSpace _) (fun t => (hpos t).le) (hpos 0).ne'
  have hint : Integrable f circleProbability := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold diskCauchyTransform diskBoundaryHerglotz
  rw [actual_circleAverage_haar]
  change 1/2<((1+∫ t,f t ∂circleProbability)/2).re
  rw [Complex.div_ofNat_re,Complex.add_re,Complex.one_re]
  have he : (∫ t,f t ∂circleProbability).re=∫ t,(f t).re ∂circleProbability := (integral_re hint).symm
  rw [he]
  exact (by simpa [Function.comp_def] using hi : 0<∫ t,(f t).re ∂circleProbability) |> (fun h=>by linarith)

theorem diskTheta_norm_lt_one (α : Multiset ℂ) (p r I : ℝ) (hI : 0<I)
    (hα : ∀ t∈α,‖t‖<1) (hr0 : 0<r) (hr1 : r<1) {w : ℂ} (hw : ‖w‖<1) :
    ‖diskTheta α p r I w‖<1 := by
  let M := diskCauchyTransform α p r I w
  have hM := diskCauchyTransform_re_gt_half α p r I hI hα hr0 hr1 hw
  change 1/2<M.re at hM
  have hn : M≠0 := by intro h; simp [h] at hM; linarith
  have h : ‖M-1‖^2<‖M‖^2 := by
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,sub_zero]
    nlinarith
  have h' : ‖M-1‖<‖M‖ := by nlinarith [norm_nonneg (M-1),norm_nonneg M]
  change ‖1-M⁻¹‖<1
  rw [show 1-M⁻¹=(M-1)/M by field_simp,norm_div,div_lt_one (norm_pos_iff.mpr hn)]
  exact h'

end R552
