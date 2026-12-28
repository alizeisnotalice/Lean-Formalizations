module
public import R552.ActualRootCauchyStationarity
public import R552.ActualCircleGeometry
public import Mathlib.Analysis.Complex.Poisson
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate Interval

def normalizedExtremalWeight (n : ℕ) (p : StrictExponent) (z : ℂ) : ℝ :=
    ‖(extremalPolynomial n p).eval z‖^(p:ℝ)/circleMinimum n p

def toothWeight (n : ℕ) (p : StrictExponent) (z : ℂ) : ℝ :=
    (1-z.re)*normalizedExtremalWeight n p z

theorem normalizedExtremalWeight_continuous (n : ℕ) (p : StrictExponent) :
    Continuous (normalizedExtremalWeight n p) :=
  ((extremalPolynomial n p).continuous.norm.rpow_const (fun _ => Or.inr (by linarith [p.2]))).div_const _

theorem toothWeight_continuous (n : ℕ) (p : StrictExponent) : Continuous (toothWeight n p) :=
  (continuous_const.sub Complex.continuous_re).mul (normalizedExtremalWeight_continuous n p)

theorem toothWeight_nonnegative {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : ‖z‖=1) :
    0≤toothWeight n p z := by
  have h : 0≤1-z.re := sub_nonneg.mpr ((Complex.re_le_norm z).trans_eq hz)
  apply mul_nonneg h (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)
  exact (inv_pos.mpr (circleEvaluation_positive (by linarith [p.2]))).le

theorem toothWeight_positive {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : ‖z‖=1)
    (h1 : z≠1) (hP : (extremalPolynomial n p).eval z≠0) :
    0<toothWeight n p z := by
  have h : 0<1-z.re := by
    by_contra! h
    have h' := Complex.re_le_norm z
    rw [hz] at h'
    have he : z.re=1 := by linarith
    have hs : z.re^2+z.im^2=1 := by simpa [Complex.normSq_apply, pow_two] using (show Complex.normSq z=1 from by rw [Complex.normSq_eq_norm_sq,hz]; norm_num)
    have hi : z.im=0 := by nlinarith
    exact h1 (Complex.ext he (by simpa using hi))
  exact mul_pos h (div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hP) _)
    (inv_pos.mpr (circleEvaluation_positive (by linarith [p.2]))))

/-- Actual periodic Herglotz integral after the analytic substitution w=exp(iz). -/
def diskToothHerglotz (n : ℕ) (p : StrictExponent) (w : ℂ) : ℂ :=
  Real.circleAverage (fun z => herglotzRieszKernel 0 w z*(toothWeight n p z:ℂ)) 0 1

def diskToothG (n : ℕ) (p : StrictExponent) (w : ℂ) : ℂ :=
  Complex.I*diskToothHerglotz n p w

theorem diskToothHerglotz_analytic (n : ℕ) (p : StrictExponent) :
    AnalyticOnNhd ℂ (diskToothHerglotz n p) (Metric.sphere 0 1)ᶜ := by
  have hcont : Continuous (fun z => (toothWeight n p z:ℂ)) :=
    Complex.continuous_ofReal.comp (toothWeight_continuous n p)
  have hint : CircleIntegrable (fun z => (toothWeight n p z:ℂ)) 0 1 := hcont.continuousOn.circleIntegrable (by norm_num)
  unfold diskToothHerglotz
  simpa only [smul_eq_mul,abs_one] using
    (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hint)

theorem diskToothG_analytic (n : ℕ) (p : StrictExponent) :
    AnalyticOnNhd ℂ (diskToothG n p) (Metric.ball 0 1) := by
  apply (analyticOnNhd_const.mul (diskToothHerglotz_analytic n p)).mono
  intro w hw
  simp only [Set.mem_compl_iff,Metric.mem_sphere]
  exact ne_of_lt hw

theorem diskToothG_positive_im {n : ℕ} (p : StrictExponent) {w : ℂ} (hw : ‖w‖<1) :
    0<(diskToothG n p w).im := by
  let z (x : CirclePoint) : ℂ := AddCircle.toCircle x
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu (x : CirclePoint) : ‖z x‖=1 := Circle.norm_coe _
  have hden (x : CirclePoint) : z x-w≠0 := sub_ne_zero.mpr (fun h => by have he := hu x; rw [h] at he; linarith)
  let f (x : CirclePoint) := herglotzRieszKernel 0 w (z x)*(toothWeight n p (z x):ℂ)
  have hK : Continuous (fun x => herglotzRieszKernel 0 w (z x)) := by
    simp only [herglotzRieszKernel_def,sub_zero]
    exact (hz.add continuous_const).div (hz.sub continuous_const) hden
  have hf : Continuous f := hK.mul (Complex.continuous_ofReal.comp ((toothWeight_continuous n p).comp hz))
  have he (x : CirclePoint) : (f x).re=
      poissonKernel 0 w (z x)*toothWeight n p (z x) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    simp [f,Complex.mul_re]
  have hnn (x : CirclePoint) : 0≤(f x).re := by
    rw [he,poissonKernel_def,sub_zero,sub_zero,hu]
    exact mul_nonneg (div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _))
      (toothWeight_nonnegative p (hu x))
  obtain ⟨x,hx,h1,h'⟩ := actual_circle_polynomial_avoid (extremalPolynomial_ne_zero n p) 1
  have hfp : 0<(f x).re := by
    rw [he,poissonKernel_def,sub_zero,sub_zero,hu]
    exact mul_pos (div_pos (by nlinarith [norm_nonneg w]) (sq_pos_of_pos (norm_pos_iff.mpr (hden x))))
      (toothWeight_positive p (hu x) h1 hx)
  letI : Measure.IsOpenPosMeasure circleProbability := inferInstanceAs (Measure.IsOpenPosMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have hi := (Complex.continuous_re.comp hf).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ:=circleProbability) (HasCompactSupport.of_compactSpace _) hnn hfp.ne'
  have hfint : Integrable f circleProbability := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold diskToothG diskToothHerglotz
  rw [actual_circleAverage_haar,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add]
  change 0<RCLike.re (∫ x,f x ∂circleProbability)
  rw [←integral_re hfint]
  exact hi

end R552
