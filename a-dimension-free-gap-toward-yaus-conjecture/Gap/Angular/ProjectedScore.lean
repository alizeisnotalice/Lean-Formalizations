module

public import Gap.Angular.AngularIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Orthogonal projection onto the complement of a line represented by a unit vector. -/
noncomputable def lineComplement (e : H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - (innerSL ℝ e).smulRight e

theorem lineComplement_apply (e z : H) :
    lineComplement e z = z - ⟪e, z⟫ • e := rfl

theorem norm_lineComplement_sq {e z : H} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) :
    ‖lineComplement e z‖ ^ 2 = lineGap e z := by
  rw [lineComplement_apply, ← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, he, hz,
    Real.norm_eq_abs, mul_one, sq_abs, real_inner_comm z e, lineGap]
  ring

/-- Squared vector-valued Cauchy–Schwarz under a common measure. -/
theorem norm_integral_smul_sq_le {f : α → ℝ} {V : α → H}
    (hf : MemLp f 2 μ) (hV : MemLp V 2 μ) :
    ‖∫ a, f a • V a ∂μ‖ ^ 2 ≤ (∫ a, ‖V a‖ ^ 2 ∂μ) * (∫ a, (f a)^2 ∂μ) := by
  have hnorm := norm_integral_le_integral_norm (μ := μ) (fun a ↦ f a • V a)
  simp only [norm_smul, Real.norm_eq_abs] at hnorm
  have hholder := integral_abs_mul_le_sqrt_mul_sqrt hf hV.norm
  simp only [abs_of_nonneg (norm_nonneg (V _))] at hholder
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hholder) 2
  rw [mul_pow, Real.sq_sqrt, Real.sq_sqrt] at hsq
  · simpa only [mul_comm] using hsq
  · exact integral_nonneg fun _ ↦ sq_nonneg _
  · exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Projecting the signed normal score leaves exactly the sample angular weight. -/
theorem projectedScore_le
    [CompleteSpace H] {e : H} (he : ‖e‖ = 1)
    (F score : α → ℝ) (ν : α → H)
    (hν : ∀ᵐ a ∂μ, ‖ν a‖ = 1) (hs : MemLp score 2 μ)
    (hp : MemLp (fun a ↦ F a • lineComplement e (ν a)) 2 μ)
    (hi : Integrable (fun a ↦ score a • (F a • ν a)) μ) :
    ‖lineComplement e (-∫ a, score a • (F a • ν a) ∂μ)‖ ^ 2 ≤
      (∫ a, F a ^ 2 * lineGap e (ν a) ∂μ) * (∫ a, score a ^ 2 ∂μ) := by
  rw [map_neg, norm_neg, ← (lineComplement e).integral_comp_comm hi]
  simp only [map_smul]
  have hcs := norm_integral_smul_sq_le hs hp
  have hE : ∫ a, ‖F a • lineComplement e (ν a)‖ ^ 2 ∂μ =
      ∫ a, F a ^ 2 * lineGap e (ν a) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hν] with a ha
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_lineComplement_sq he ha]
  simpa only [hE] using hcs

/-- The integrated normal log-score bound from the pointwise log-Hessian lower
bound and the time identity for the kernel weighted by the stationary stress. -/
theorem normalScore_integral_le {score directionalHess : α → ℝ} {p p' v : ℝ}
    [IsFiniteMeasure μ] (hp : μ.real Set.univ = p)
    (hs : MemLp score 2 μ) (hh : Integrable directionalHess μ)
    (hHess : ∀ᵐ a ∂μ, -(1 / (2 * v)) ≤ directionalHess a)
    (hHeat : (∫ a, directionalHess a + score a ^ 2 ∂μ) = p') :
    (∫ a, score a ^ 2 ∂μ) ≤ p' + p / (2 * v) := by
  have hlow := integral_mono_ae
    (integrable_const (-(1 / (2 * v)))) hh hHess
  rw [integral_const, hp, smul_eq_mul] at hlow
  have hs₂ : Integrable (fun a ↦ score a ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hs.integrable_norm_pow (p := 2) (by decide)
  rw [integral_add hh hs₂] at hHeat
  linarith [show p * -(1 / (2 * v)) = -(p / (2 * v)) by ring]

end YauGap
