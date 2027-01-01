module
public import Gap.Core.Replacement.Signed
public import Gap.Selection.FirstVariationDensity

/-! # The proof passes to arbitrary finite initial measures, including zero -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

theorem replacement_of_bounds {σ : Measure (Amb n)} [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) (h : Bounds (firstVariationDensity σ) K)
    (hφ : ContDiff ℝ ∞ φ) (ht : 0 < t) (ht1 : t ≤ 1) :
    |∫ z, (φ z - heatApply (kernel n) t φ z) ∂σ| ≤
      price K * (roundSupNorm φ/(1+|Real.log t|) + t^(1/8:ℝ)*dir φ) := by
  have hP := (actual_heat_kernel hn).2.2.2 φ hφ
  have hi := (finite_round_param hσ).integrable hφ.continuous
  have hj := (finite_round_param hσ).integrable (hP.2.1 t ht).continuous
  rw [integral_sub hi hj,← firstVariationDensity_duality hn hσ ht hφ.continuous]
  apply le_of_tendsto ((firstVariationDensity_weak_zero hn hσ hφ).sub_const
    (pair (firstVariationDensity σ) φ t)).abs
  have hu : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ t :=
    (eventually_le_nhds ht).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hu] with s hs hst
  exact h.signed hn hφ hs hst ht1

theorem replacement_glue (step : ∀ budget : ℝ, 0 ≤ budget →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (σ : Measure (Amb n)) (A : Amb n → End n) (F : Amb n → Amb n),
        HasFirstVariationStress σ A F budget → 0 < σ.real univ →
        Bounds (firstVariationDensity σ) K) : proposition32Target kernel := by
  intro budget hbudget
  obtain ⟨K,hK,h⟩ := step budget hbudget
  refine ⟨price K,price_nonneg hK,?_⟩
  intro n hn σ A F hσ φ hφ t ht ht1
  have : IsFiniteMeasure σ := hσ.1
  by_cases hz : σ = 0
  · subst σ
    rw [integral_zero_measure,abs_zero]
    have hm := sup_nonneg hφ.continuous
    have hk := price_nonneg hK
    positivity
  · have hp : 0 < σ.real univ := ENNReal.toReal_pos
      (mt Measure.measure_univ_eq_zero.mp hz) (measure_ne_top _ _)
    exact replacement_of_bounds (by omega) hσ.2.1 (h n hn σ A F hσ hp) hφ ht (by linarith)

end YauGap.Replacement
