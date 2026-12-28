module
public import R552.ActualCirclePolynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Complex.Poisson
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate Interval

theorem circle_toCircle_real (t : ℝ) :
    (AddCircle.toCircle (t:CirclePoint):ℂ)=Complex.exp ((t:ℂ)*Complex.I) := by
  rw [AddCircle.toCircle_apply_mk]
  have he : 2*Real.pi/(2*Real.pi)*t=t := by field_simp
  rw [he,Circle.coe_exp]

theorem actual_circleAverage_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ→E) :
    Real.circleAverage f 0 1=(∫ x : CirclePoint,f (AddCircle.toCircle x:ℂ) ∂circleProbability) := by
  rw [Real.circleAverage_def,circleProbability,AddCircle.integral_haarAddCircle,
    ←AddCircle.intervalIntegral_preimage (2*Real.pi) 0,zero_add]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change f (circleMap 0 1 t)=f (AddCircle.toCircle (t:CirclePoint):ℂ)
  rw [circle_toCircle_real]
  simp [circleMap]

theorem actual_circle_single_point_ae {b : ℂ} (hb : ‖b‖=1) :
    ∀ᵐ x ∂circleProbability,conj b*(AddCircle.toCircle x:ℂ)≠1 := by
  let ζ : Circle := ⟨b,by change b∈Metric.sphere (0:ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hb⟩
  let y := (AddCircle.homeomorphCircle (T:=2*Real.pi) (by positivity)).symm ζ
  have hy : (AddCircle.toCircle y:ℂ)=b := by
    rw [←AddCircle.homeomorphCircle_apply (by positivity : (2*Real.pi)≠0)]
    exact congrArg Subtype.val ((AddCircle.homeomorphCircle (T:=2*Real.pi) (by positivity)).apply_symm_apply ζ)
  have hbn : b*conj b=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hb]; norm_num
  letI : Measure.IsAddHaarMeasure circleProbability := inferInstanceAs (Measure.IsAddHaarMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  letI : NullSingletonClass circleProbability := inferInstanceAs (NullSingletonClass (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  filter_upwards [Measure.ae_ne circleProbability y] with x hxy
  intro h
  have he : (AddCircle.toCircle x:ℂ)=b := by
    calc _=b*(conj b*(AddCircle.toCircle x:ℂ)) := by rw [←mul_assoc,hbn,one_mul]
      _=_ := by rw [h,mul_one]
  apply hxy
  apply AddCircle.injective_toCircle (by positivity : (2*Real.pi)≠0)
  exact Subtype.ext (he.trans hy.symm)

theorem actual_circle_ae_ne {s : ℂ} (hs : ‖s‖=1) :
    ∀ᵐ t ∂circleProbability,(AddCircle.toCircle t:ℂ)≠s := by
  have he := actual_circle_single_point_ae hs
  filter_upwards [he] with t ht
  intro h
  apply ht
  rw [h,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hs]
  norm_num

theorem actual_circle_polynomial_ae_ne_zero {P : Polynomial ℂ} (hP : P≠0) :
    ∀ᵐ t ∂circleProbability,P.eval (AddCircle.toCircle t:ℂ)≠0 := by
  classical
  let U := P.roots.toFinset
  have hall : ∀ u : U,∀ᵐ t ∂circleProbability,(AddCircle.toCircle t:ℂ)≠(u:ℂ) := by
    intro u
    by_cases h : ‖(u:ℂ)‖=1
    · exact actual_circle_ae_ne h
    · apply ae_of_all
      intro t he
      exact h (he ▸ Circle.norm_coe _)
  filter_upwards [ae_all_iff.mpr hall] with t ht
  intro h
  have hm : (AddCircle.toCircle t:ℂ)∈U := by
    simpa [U] using (Polynomial.mem_roots hP).mpr h
  exact ht ⟨_,hm⟩ rfl

end R552
