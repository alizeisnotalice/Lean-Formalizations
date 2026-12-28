module
public import R552.ActualCircleCauchy
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def toothKernel (w z : ℂ) : ℂ := (z+w)/(z-w)

theorem toothKernel_eq_Herglotz (w z : ℂ) : toothKernel w z=herglotzRieszKernel 0 w z := by
  simp [toothKernel,herglotzRieszKernel_def]

theorem unit_conj_inv {z : ℂ} (hz : ‖z‖=1) : conj z=z⁻¹ := by
  have hn : z≠0 := fun h => by simp [h] at hz
  rw [←one_div]
  apply (eq_div_iff hn).2
  simpa [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]

theorem unit_re_quot {z : ℂ} (hz : ‖z‖=1) : (z.re:ℂ)=(z+z⁻¹)/2 := by
  rw [←unit_conj_inv hz]
  apply Complex.ext <;> simp [Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> ring

theorem unit_im_quot {z : ℂ} (hz : ‖z‖=1) : Complex.I*(z.im:ℂ)=(z-z⁻¹)/2 := by
  rw [←unit_conj_inv hz]
  apply Complex.ext <;> simp [Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> ring

theorem toothKernel_weight_identity {s z : ℂ} (hs : ‖s‖=1) (hz : ‖z‖=1) (hne : z≠s) :
    (1-(z.re:ℂ))*toothKernel s z=(1-(s.re:ℂ))*toothKernel s z-Complex.I*((z.im:ℂ)+(s.im:ℂ)) := by
  have hs0 : s≠0 := fun h => by simp [h] at hs
  have hz0 : z≠0 := fun h => by simp [h] at hz
  rw [unit_re_quot hz,unit_re_quot hs,mul_add,unit_im_quot hz,unit_im_quot hs]
  unfold toothKernel
  field_simp [hs0,hz0,sub_ne_zero.mpr hne]
  ring

theorem toothKernel_product_identity {s z w : ℂ} (hzs : z≠s) (hzw : z≠w) (hws : w≠s) :
    toothKernel w z*toothKernel s z=1+toothKernel s w*(toothKernel w z-toothKernel s z) := by
  unfold toothKernel
  field_simp [sub_ne_zero.mpr hzs,sub_ne_zero.mpr hzw,sub_ne_zero.mpr hws]
  ring

theorem toothKernel_at_evaluation {s : ℂ} (hs : ‖s‖=1) (hs1 : s≠1) :
    (1-(s.re:ℂ))*toothKernel s 1=Complex.I*(s.im:ℂ) := by
  have hs0 : s≠0 := fun h => by simp [h] at hs
  rw [unit_re_quot hs,unit_im_quot hs]
  unfold toothKernel
  field_simp [hs0,sub_ne_zero.mpr hs1.symm]
  ring

theorem toothWeight_haar_eq {n : ℕ} (p : StrictExponent) (w : ℂ) :
    diskToothHerglotz n p w=
      ∫ t : CirclePoint,toothKernel w (AddCircle.toCircle t:ℂ)*
        (toothWeight n p (AddCircle.toCircle t:ℂ):ℂ) ∂circleProbability := by
  unfold diskToothHerglotz
  rw [actual_circleAverage_haar]
  simp_rw [toothKernel_eq_Herglotz]

theorem normalizedExtremalWeight_boundary {n : ℕ} (p : StrictExponent) (t : CirclePoint) :
    normalizedExtremalWeight n p (AddCircle.toCircle t:ℂ)=extremalDensity n p t/circleMinimum n p := by
  unfold normalizedExtremalWeight extremalDensity extremalPolynomial coeffBoundary
  rw [coeffPolynomial_eval]

theorem actual_extremalDensity_even {n : ℕ} (p : StrictExponent) :
    ∀ t : CirclePoint,extremalDensity n p (-t)=extremalDensity n p t := by
  intro t
  let a := normalizedExtremizer n p
  have hc : conjCoeff a=a := by
    funext i
    exact (actual_extremizer_real_palindromic n p).1 i
  unfold extremalDensity coeffBoundary
  rw [AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
  change ‖coeffEval a (conj (AddCircle.toCircle t:ℂ))‖^(p:ℝ)=_
  have he := conjCoeff_eval a (AddCircle.toCircle t:ℂ)
  rw [hc] at he
  rw [←Complex.norm_conj,←he]

theorem actual_extremal_sine_moment {n : ℕ} (p : StrictExponent) :
    (∫ t : CirclePoint,(AddCircle.toCircle t:ℂ).im*extremalDensity n p t ∂circleProbability)=0 := by
  let f (t : CirclePoint) := (AddCircle.toCircle t:ℂ).im*extremalDensity n p t
  have he (t : CirclePoint) : f (-t)=-f t := by
    unfold f
    rw [actual_extremalDensity_even,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
    change (conj (AddCircle.toCircle t:ℂ)).im*extremalDensity n p t=_
    simp [Complex.conj_im,neg_mul]
  letI : Measure.IsAddHaarMeasure circleProbability := inferInstanceAs (Measure.IsAddHaarMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  letI : Measure.IsNegInvariant circleProbability := inferInstanceAs (Measure.IsNegInvariant (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have hi := (Measure.measurePreserving_neg circleProbability).integral_comp
    (Homeomorph.neg CirclePoint).measurableEmbedding f
  simp_rw [he] at hi
  rw [integral_neg] at hi
  linarith

end R552
