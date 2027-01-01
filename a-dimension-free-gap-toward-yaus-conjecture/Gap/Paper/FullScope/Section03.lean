module
public import Gap.Paper.Hyper
public import Gap.Paper.Replacement
public import Gap.Paper.Potential

@[expose] public noncomputable section

namespace YauGap.Paper
section
open MeasureTheory
open scoped ContDiff ENNReal
open YauGap.Heat YauGap.Selection

/- Original numbered environment 3.1: log_sobolev_and_hypercontractivity; actual original source declaration YauGap.Paper.lemma_3_1. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_3_1_log_sobolev_and_hypercontractivity {n : ℕ} (hn : 2 ≤ n) :
    (∀ g : Amb n → ℝ, ContDiff ℝ ∞ g →
      entropy (round n) (fun x => (g x)^2) ≤ 2*(∫ x, ‖gradS g x‖^2 ∂round n)) ∧
    ∀ (p₀ : ℝ), 1 < p₀ → ∀ g : Amb n → ℝ, MemLp g (ENNReal.ofReal p₀) (round n) →
      ∀ t ≥ 0,
        eLpNorm (heatApply (kernel n) t g)
          (ENNReal.ofReal (1+(p₀-1)*Real.exp (2*t))) (round n) ≤
            eLpNorm g (ENNReal.ofReal p₀) (round n) := by
  first
  | exact YauGap.Paper.lemma_3_1
  | apply YauGap.Paper.lemma_3_1 <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory Set
open scoped ContDiff
open YauGap.Selection YauGap.Heat

/- Original numbered environment 3.2: bounded_first_variation_heat_replacement; actual original source declaration YauGap.Paper.proposition_3_2. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_3_2_bounded_first_variation_heat_replacement :
    ∀ budget : ℝ, 0 ≤ budget → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ (σ : Measure (Amb n)) (A : Amb n → End n) (F : Amb n → Amb n),
        HasFirstVariationStress σ A F budget →
        ∀ φ : Amb n → ℝ, ContDiff ℝ ∞ φ → ∀ h : ℝ, 0 < h → h ≤ 1/2 →
          |∫ x, (φ x - heatApply (kernel n) h φ x) ∂σ| ≤
            C*(roundSupNorm φ/(1+|Real.log h|) +
              h^(1/8 : ℝ) * Real.sqrt (∫ x, ‖gradS φ x‖^2 ∂round n)) := by
  first
  | exact YauGap.Paper.proposition_3_2
  | apply YauGap.Paper.proposition_3_2 <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory Set
open scoped ContDiff
open YauGap.Selection YauGap.Heat

/- Original numbered environment 3.2: difference_of_admissible_stresses; actual original source declaration YauGap.Paper.heat_replacement_difference. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_3_2_difference_of_admissible_stresses (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (σ τ : Measure (Amb n)) (A B : Amb n → End n) (F G : Amb n → Amb n),
        HasFirstVariationStress σ A F K → HasFirstVariationStress τ B G L →
        ∀ φ : Amb n → ℝ, ContDiff ℝ ∞ φ → ∀ h : ℝ, 0 < h → h ≤ 1/2 →
          |(∫ x, (φ x - heatApply (kernel n) h φ x) ∂σ) -
            (∫ x, (φ x - heatApply (kernel n) h φ x) ∂τ)| ≤
            C*(roundSupNorm φ/(1+|Real.log h|) +
              h^(1/8 : ℝ) * Real.sqrt (∫ x, ‖gradS φ x‖^2 ∂round n)) := by
  first
  | exact YauGap.Paper.heat_replacement_difference
  | apply YauGap.Paper.heat_replacement_difference <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory Filter Set
open scoped Topology ContDiff
open YauGap.Selection YauGap.Moving YauGap.Geometry

/- Original numbered environment 3.3: low_frequency_amplitude; actual original source declaration YauGap.Paper.lemma_3_3. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_3_3_low_frequency_amplitude : ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, ∀ hn : 2 ≤ n, ∀ (ρ : Amb n → ℝ) (A : Amb n → End n) (h : SmoothPair ρ A)
      (z : Lp ℝ 2 (weighted ρ)), InIntrinsicBand hn h z → ‖z‖ ≤ 1 →
      ∀ (v : Amb n → ℝ) (dv : Amb n → Amb n), VolumeHOne v dv →
      (∫ x, (v x)^2 ∂round n) + (∫ x, ‖dv x‖^2 ∂round n) ≤ K^2 →
      ∀ J : ℕ, 3 ≤ J → ∃ j : ℕ, J ≤ j ∧ j ≤ 2*J ∧
        let L : ℝ := 2^j
        L^2 * (∫ x in {x | L < |v x|}, (z x)^2 ∂weighted ρ) ≤ C*(J : ℝ)^(-1/8 : ℝ) := by
  first
  | exact YauGap.Paper.lemma_3_3
  | apply YauGap.Paper.lemma_3_3 <;> assumption
end
end YauGap.Paper

