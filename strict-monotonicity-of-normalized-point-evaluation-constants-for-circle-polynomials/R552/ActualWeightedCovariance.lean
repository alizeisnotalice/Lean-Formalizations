module
public import R552.ActualCovariance
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

section Weighted
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem actual_weighted_covariance_identity (h f g : X→ℝ) (hh : Continuous h)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x,∫ y,h x*h y*(f x-f y)*(g x-g y) ∂μ ∂μ)=
      2*((∫ x,h x ∂μ)*(∫ x,h x*(f x*g x) ∂μ)-
        (∫ x,h x*f x ∂μ)*(∫ x,h x*g x ∂μ)) := by
  have hi (k : X→ℝ) (hk : Continuous k) : Integrable k μ :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : X) : (∫ y,h x*h y*(f x-f y)*(g x-g y) ∂μ)=
      h x*(f x*g x)*(∫ y,h y ∂μ)-h x*f x*(∫ y,h y*g y ∂μ)-
        h x*g x*(∫ y,h y*f y ∂μ)+h x*(∫ y,h y*(f y*g y) ∂μ) := by
    simp_rw [show ∀ y,h x*h y*(f x-f y)*(g x-g y)=
      h x*(f x*g x)*h y-(h x*f x)*(h y*g y)-(h x*g x)*(h y*f y)+h x*(h y*(f y*g y))
      from fun y => by ring]
    rw [integral_add,integral_sub,integral_sub,integral_const_mul,integral_const_mul,integral_const_mul,
      integral_const_mul]
    · exact (hi h hh).const_mul _
    · exact (hi _ (hh.mul hg)).const_mul _
    · exact ((hi h hh).const_mul _).sub ((hi _ (hh.mul hg)).const_mul _)
    · exact (hi _ (hh.mul hf)).const_mul _
    · exact (((hi h hh).const_mul _).sub ((hi _ (hh.mul hg)).const_mul _)).sub
        ((hi _ (hh.mul hf)).const_mul _)
    · exact (hi _ (hh.mul (hf.mul hg))).const_mul _
  simp_rw [he]
  rw [integral_add,integral_sub,integral_sub,integral_mul_const,integral_mul_const,integral_mul_const,integral_mul_const]
  · ring
  · exact (hi _ (hh.mul (hf.mul hg))).mul_const _
  · exact (hi _ (hh.mul hf)).mul_const _
  · exact ((hi _ (hh.mul (hf.mul hg))).mul_const _).sub ((hi _ (hh.mul hf)).mul_const _)
  · exact (hi _ (hh.mul hg)).mul_const _
  · exact (((hi _ (hh.mul (hf.mul hg))).mul_const _).sub ((hi _ (hh.mul hf)).mul_const _)).sub
      ((hi _ (hh.mul hg)).mul_const _)
  · exact (hi _ hh).mul_const _

theorem actual_weighted_covariance_strict_positive [FirstCountableTopology X] [LocallyCompactSpace X] [Measure.IsOpenPosMeasure μ]
    (h f g : X→ℝ) (hh : Continuous h) (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ x,0≤h x) (hco : ∀ x y,0≤(f x-f y)*(g x-g y))
    (hstrict : ∃ x y,0<h x ∧ 0<h y ∧ 0<(f x-f y)*(g x-g y)) :
    (∫ x,h x*f x ∂μ)*(∫ x,h x*g x ∂μ)<
      (∫ x,h x ∂μ)*(∫ x,h x*(f x*g x) ∂μ) := by
  let F (x y : X) := h x*h y*(f x-f y)*(g x-g y)
  have hF : Continuous (Function.uncurry F) :=
    (((hh.comp continuous_fst).mul (hh.comp continuous_snd)).mul
      ((hf.comp continuous_fst).sub (hf.comp continuous_snd))).mul
      ((hg.comp continuous_fst).sub (hg.comp continuous_snd))
  have hP (x y : X) : 0≤F x y := by
    unfold F
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (h0 x) (h0 y)) (hco x y)
  obtain ⟨x,y,hx,hy,hxy⟩ := hstrict
  have hFxy : 0<F x y := by
    unfold F
    rw [mul_assoc]
    exact mul_pos (mul_pos hx hy) hxy
  have hcont (x : X) : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
  have hp : 0<∫ y,F x y ∂μ := (hcont x).integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ:=μ)
    (HasCompactSupport.of_compactSpace _) (hP x) hFxy.ne'
  have hI : Continuous (fun x => ∫ y,F x y ∂μ) := by
    simpa [Measure.restrict_univ] using continuous_parametric_integral_of_continuous (μ:=μ) hF (s:=univ) isCompact_univ
  have hI0 (x : X) : 0≤∫ y,F x y ∂μ := integral_nonneg (hP x)
  have hpositive := hI.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ:=μ)
    (HasCompactSupport.of_compactSpace _) hI0 hp.ne'
  rw [show (∫ x,∫ y,F x y ∂μ ∂μ)=_ from actual_weighted_covariance_identity h f g hh hf hg] at hpositive
  linarith

theorem actual_weighted_covariance_strict_negative [FirstCountableTopology X] [LocallyCompactSpace X] [Measure.IsOpenPosMeasure μ]
    (h f g : X→ℝ) (hh : Continuous h) (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ x,0≤h x) (hco : ∀ x y,(f x-f y)*(g x-g y)≤0)
    (hstrict : ∃ x y,0<h x ∧ 0<h y ∧ (f x-f y)*(g x-g y)<0) :
    (∫ x,h x ∂μ)*(∫ x,h x*(f x*g x) ∂μ)<
      (∫ x,h x*f x ∂μ)*(∫ x,h x*g x ∂μ) := by
  have hco' (x y : X) : 0≤(f x-f y)*((-g x)-(-g y)) := by
    have H := hco x y
    nlinarith
  obtain ⟨x,y,hx,hy,hxy⟩ := hstrict
  have hstrict' : ∃ x y,0<h x ∧ 0<h y ∧ 0<(f x-f y)*((-g x)-(-g y)) := by
    exact ⟨x,y,hx,hy,by nlinarith⟩
  have H := actual_weighted_covariance_strict_positive (μ:=μ) h f (fun x => -g x) hh hf hg.neg h0 hco' hstrict'
  simp_rw [mul_neg,integral_neg] at H
  nlinarith

end Weighted
end R552
