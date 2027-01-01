module
public import Gap.Core.Replacement.Initial
public import Gap.Selection.FirstVariationEvolution

/-! # Proposition 3.2. Heat replacement for finite measures with bounded first variation -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace YauGap.Paper
open YauGap.Selection YauGap.Heat

theorem proposition_3_2 :
    ∀ budget : ℝ, 0 ≤ budget → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ (σ : Measure (Amb n)) (A : Amb n → End n) (F : Amb n → Amb n),
        HasFirstVariationStress σ A F budget →
        ∀ φ : Amb n → ℝ, ContDiff ℝ ∞ φ → ∀ h : ℝ, 0 < h → h ≤ 1/2 →
          |∫ x, (φ x - heatApply (kernel n) h φ x) ∂σ| ≤
            C*(roundSupNorm φ/(1+|Real.log h|) +
              h^(1/8 : ℝ) * Real.sqrt (∫ x, ‖gradS φ x‖^2 ∂round n)) :=
  Replacement.replacement_glue firstVariationDensity_replacementBounds

theorem heat_replacement_difference (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (σ τ : Measure (Amb n)) (A B : Amb n → End n) (F G : Amb n → Amb n),
        HasFirstVariationStress σ A F K → HasFirstVariationStress τ B G L →
        ∀ φ : Amb n → ℝ, ContDiff ℝ ∞ φ → ∀ h : ℝ, 0 < h → h ≤ 1/2 →
          |(∫ x, (φ x - heatApply (kernel n) h φ x) ∂σ) -
            (∫ x, (φ x - heatApply (kernel n) h φ x) ∂τ)| ≤
            C*(roundSupNorm φ/(1+|Real.log h|) +
              h^(1/8 : ℝ) * Real.sqrt (∫ x, ‖gradS φ x‖^2 ∂round n)) := by
  obtain ⟨C,hC,hσ⟩ := proposition_3_2 K hK
  obtain ⟨D,hD,hτ⟩ := proposition_3_2 L hL
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro n hn σ τ A B F G ha hb φ hφ t ht hu
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hσ n hn σ A F ha φ hφ t ht hu)
    (hτ n hn τ B G hb φ hφ t ht hu))

end YauGap.Paper
