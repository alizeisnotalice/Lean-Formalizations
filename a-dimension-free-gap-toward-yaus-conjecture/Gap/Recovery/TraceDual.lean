module

public import Gap.Recovery.PositiveTraceTensor
public import Gap.Angular.AngularIntegrals

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Metric Selection Moving Heat
open scoped ContDiff

variable {n : ℕ}

def positiveTraceLaw (f : Lp ℝ 2 (round n)) : Measure (Amb n) :=
  (round n).withDensity (fun x => ENNReal.ofReal (f x))

theorem integral_positiveTraceLaw (f : Lp ℝ 2 (round n))
    (hf : ∀ᵐ x ∂round n, 0 ≤ f x) (g : Amb n → ℝ) :
    (∫ x, g x ∂positiveTraceLaw f) = ∫ x, f x * g x ∂round n := by
  unfold positiveTraceLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (Lp.stronglyMeasurable f).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hf.mono fun x hx => by
    change (ENNReal.ofReal (f x)).toReal • g x = f x * g x
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul])

theorem memLp_positiveTraceLaw_of_continuous (f : Lp ℝ 2 (round n)) {Y : Amb n → ℝ}
    (hY : Continuous Y) : MemLp Y 2 (positiveTraceLaw f) := by
  let μ := positiveTraceLaw f
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal ((Lp.memLp f).integrable (by norm_num)).2
  have hSupport : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le (round_support n)
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hY.continuousOn
  exact MemLp.of_bound hY.aestronglyMeasurable B
    (hSupport.mono fun x hx => hB x (mem_sphere_zero_iff_norm.mpr hx))

/-- Scalar dual consequence of the actual positive trace estimate.
The ratio belongs to L² of the positive reference law, so the formula
also covers reference laws whose density vanishes on part of the sphere. -/
theorem actual_round_trace_dual (hn : 0 < n)
    (f : Lp ℝ 2 (round n)) (r : Amb n → ℝ) (hr : MemLp r 2 (positiveTraceLaw f))
    {Y : Amb n → ℝ} (hY : ContDiff ℝ ∞ Y)
    {M l B : ℝ} (hM : 0 ≤ M) (hl : 0 < l) (hB : 0 ≤ B)
    (hF : ∀ᵐ y ∂round n, 0 ≤ f y ∧ f y ≤ M)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t f x) ≤ B) :
    (∫ x, f x * (r x * Y x) ∂round n) ^ 2 ≤
      (∫ x, r x ^ 2 ∂positiveTraceLaw f) * (B / (1 - Real.exp (-1)) *
        ∫ x, l⁻¹ * Y x ^ 2 + ‖gradS Y x‖ ^ 2 ∂round n) := by
  let μ := positiveTraceLaw f
  have hYlp : MemLp Y 2 μ := memLp_positiveTraceLaw_of_continuous f hY.continuous
  have hAbs := abs_integral_le_integral_abs (μ := μ) (f := fun x => r x * Y x)
  simp only [abs_mul] at hAbs
  have hS := hAbs.trans (integral_abs_mul_le_sqrt_mul_sqrt hr hYlp)
  have h₁ : 0 ≤ ∫ x, r x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h₂ : 0 ≤ ∫ x, Y x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hSq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hS
  rw [sq_abs, mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₂] at hSq
  have hf : ∀ᵐ x ∂round n, 0 ≤ f x := hF.mono fun _ hx => hx.1
  have hTrace := actual_round_positive_trace hn f hY hM hl hB hF hFirst
  rw [← integral_positiveTraceLaw f hf] at hTrace
  rw [← integral_positiveTraceLaw f hf]
  exact hSq.trans (mul_le_mul_of_nonneg_left hTrace h₁)

end YauGap.Recovery
