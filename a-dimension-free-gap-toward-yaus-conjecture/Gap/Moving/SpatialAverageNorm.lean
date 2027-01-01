module

public import Gap.Moving.IntervalWeightedCauchy

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

/-- The gradient and Laplacian after averaging one positive scale.
The constant spatial tail enters the positive mass budget. -/
theorem spatial_average_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t U α v A : ℝ} (ht : 0 ≤ t) (htU : t ≤ U) (hα : 0 ≤ α) (hv : 0 ≤ v)
    {f : ℝ → E} {m : ℝ → ℝ}
    (hf : ContinuousOn (fun l => ‖f l‖) (Icc t U))
    (hm : ContinuousOn m (Icc t U)) (hmp : ∀ l ∈ Icc t U, 0 < m l)
    (hM : α*(∫ l in t..U, m l) ≤ v)
    (hA : α*t*(∫ l in t..U, ‖f l‖^2/m l) ≤ A*v) :
    t*‖α • (∫ l in t..U, f l)‖^2 ≤ A*v^2 := by
  let d := ∫ l in t..U, ‖f l‖^2/m l
  have hd : 0 ≤ d := intervalIntegral.integral_nonneg htU (fun l hl =>
    div_nonneg (sq_nonneg _) (hmp l hl).le)
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) htU
  have hCS := interval_weighted_cauchy htU hf hm hmp
  have hN := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hCS
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hα]
  calc
    _ = (t*α^2)*‖∫ l in t..U, f l‖^2 := by ring
    _ ≤ (t*α^2)*((∫ l in t..U, m l)*d) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = (α*(∫ l in t..U, m l))*(α*t*d) := by ring
    _ ≤ v*(A*v) := mul_le_mul hM hA (by positivity) hv
    _ = _ := by ring

theorem spatial_average_abs {t U α v A : ℝ} (ht : 0 ≤ t) (htU : t ≤ U) (hα : 0 ≤ α)
    {f : ℝ → ℝ} (hA : α*t*(∫ l in t..U, |f l|) ≤ A*v) :
    t*|α*(∫ l in t..U, f l)| ≤ A*v := by
  rw [abs_mul,abs_of_nonneg hα]
  have hf := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := f) htU
  have he := mul_le_mul_of_nonneg_left hf (mul_nonneg hα ht)
  exact (show t*(α*|∫ l in t..U, f l|) ≤ α*t*(∫ l in t..U, |f l|) by
    nlinarith only [he]).trans hA

end YauGap.Moving
