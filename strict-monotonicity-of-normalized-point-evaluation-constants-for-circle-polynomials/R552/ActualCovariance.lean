module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

section Covariance
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem actual_covariance_identity (f g : X→ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ x,∫ y,(f x-f y)*(g x-g y) ∂μ ∂μ)=2*((∫ x,f x*g x ∂μ)-(∫ x,f x ∂μ)*(∫ x,g x ∂μ)) := by
  have hi (h : X→ℝ) (hh : Continuous h) : Integrable h μ :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : X) : (∫ y,(f x-f y)*(g x-g y) ∂μ)=
      f x*g x-f x*(∫ y,g y ∂μ)-g x*(∫ y,f y ∂μ)+(∫ y,f y*g y ∂μ) := by
    simp_rw [show ∀ y,(f x-f y)*(g x-g y)=
      f x*g x-f x*g y-g x*f y+f y*g y from fun y => by ring]
    rw [integral_add,integral_sub,integral_sub,integral_const,integral_const_mul,integral_const_mul]
    · simp [measure_univ]
    · exact integrable_const _
    · exact (hi g hg).const_mul _
    · exact (integrable_const _).sub ((hi g hg).const_mul _)
    · exact (hi f hf).const_mul _
    · exact ((integrable_const _).sub ((hi g hg).const_mul _)).sub ((hi f hf).const_mul _)
    · exact hi _ (hf.mul hg)
  simp_rw [he]
  rw [integral_add,integral_sub,integral_sub,integral_mul_const,integral_mul_const,integral_const]
  · simp [measure_univ]; ring
  · exact hi _ (hf.mul hg)
  · exact (hi f hf).mul_const _
  · exact (hi _ (hf.mul hg)).sub ((hi f hf).mul_const _)
  · exact (hi g hg).mul_const _
  · exact ((hi _ (hf.mul hg)).sub ((hi f hf).mul_const _)).sub ((hi g hg).mul_const _)
  · exact integrable_const _

theorem actual_covariance_nonpos (f g : X→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hann : ∀ x y,(f x-f y)*(g x-g y)≤0) :
    (∫ x,f x*g x ∂μ)≤(∫ x,f x ∂μ)*(∫ x,g x ∂μ) := by
  have h : (∫ x,∫ y,(f x-f y)*(g x-g y) ∂μ ∂μ)≤0 :=
    integral_nonpos fun x => integral_nonpos (hann x)
  rw [actual_covariance_identity f g hf hg] at h
  linarith

theorem actual_covariance_nonneg (f g : X→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hco : ∀ x y,0≤(f x-f y)*(g x-g y)) :
    (∫ x,f x ∂μ)*(∫ x,g x ∂μ)≤(∫ x,f x*g x ∂μ) := by
  have h : 0≤∫ x,∫ y,(f x-f y)*(g x-g y) ∂μ ∂μ :=
    integral_nonneg fun x => integral_nonneg (hco x)
  rw [actual_covariance_identity f g hf hg] at h
  linarith

theorem actual_covariance_strict_nonpos [FirstCountableTopology X] [LocallyCompactSpace X] [Measure.IsOpenPosMeasure μ]
    (f g : X→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hann : ∀ x y,(f x-f y)*(g x-g y)≤0)
    (hstrict : ∃ x y,(f x-f y)*(g x-g y)<0) :
    (∫ x,f x*g x ∂μ)<(∫ x,f x ∂μ)*(∫ x,g x ∂μ) := by
  let k (x y : X) := -((f x-f y)*(g x-g y))
  have hk : Continuous (Function.uncurry k) :=
    (((hf.comp continuous_fst).sub (hf.comp continuous_snd)).mul
      ((hg.comp continuous_fst).sub (hg.comp continuous_snd))).neg
  have hi : Continuous (fun x => ∫ y,k x y ∂μ) := by
    simpa [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ:=μ) hk (s:=univ) isCompact_univ
  obtain ⟨x,y,hy⟩ := hstrict
  have hy' : 0<k x y := neg_pos.mpr hy
  have hK (u : X) : Continuous (k u) := hk.comp (continuous_const.prodMk continuous_id)
  have hpos : 0<∫ y,k x y ∂μ :=
    (hK x).integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ:=μ)
      (HasCompactSupport.of_compactSpace _) (fun y => neg_nonneg.mpr (hann x y)) hy'.ne'
  have hnon (x : X) : 0≤∫ y,k x y ∂μ := integral_nonneg fun y => neg_nonneg.mpr (hann x y)
  have h := hi.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ:=μ)
    (HasCompactSupport.of_compactSpace _) hnon hpos.ne'
  unfold k at h
  simp_rw [integral_neg] at h
  rw [actual_covariance_identity f g hf hg] at h
  linarith
end Covariance

end R552
