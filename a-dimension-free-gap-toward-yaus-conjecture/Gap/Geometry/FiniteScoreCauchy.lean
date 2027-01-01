module

public import Gap.Moving.MovingScoreCS
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public noncomputable section

namespace YauGap.Geometry

/-- A positive weight sum retains the same score coefficient regardless
of the number of sources. -/
theorem finite_norm_sq_le_score_product {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ι) (c a b : ι → ℝ) (g : ι → E)
    (hc : ∀ i ∈ I, 0 ≤ c i) (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i)
    (hg : ∀ i ∈ I, ‖g i‖^2 ≤ a i*b i) :
    ‖∑ i ∈ I,c i • g i‖^2 ≤ (∑ i ∈ I,c i*a i)*(∑ i ∈ I,c i*b i) := by
  let u i := Real.sqrt (c i*a i)
  let v i := Real.sqrt (c i*b i)
  have h₀ : ‖∑ i ∈ I,c i • g i‖ ≤ ∑ i ∈ I,u i*v i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hCu := mul_nonneg (hc i hi) (ha i hi)
    have hCv := mul_nonneg (hc i hi) (hb i hi)
    rw [norm_smul,Real.norm_of_nonneg (hc i hi)]
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow,mul_pow,show u i^2 = c i*a i from Real.sq_sqrt hCu,
      show v i^2 = c i*b i from Real.sq_sqrt hCv]
    exact (mul_le_mul_of_nonneg_left (hg i hi) (sq_nonneg (c i))).trans_eq (by ring)
  refine (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq I u v
  have hu : (∑ i ∈ I,u i^2) = ∑ i ∈ I,c i*a i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hc i hi) (ha i hi))
  have hv : (∑ i ∈ I,v i^2) = ∑ i ∈ I,c i*b i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hc i hi) (hb i hi))
  rwa [hu,hv] at h

end YauGap.Geometry
