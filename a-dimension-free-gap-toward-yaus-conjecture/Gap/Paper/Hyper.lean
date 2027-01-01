module
public import Gap.Core.Entropy.Hypercontractivity

/-! # Lemma 3.1. Logarithmic Sobolev inequality and hypercontractivity -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace YauGap.Paper
open YauGap.Heat YauGap.Selection

theorem lemma_3_1 {n : ℕ} (hn : 2 ≤ n) :
    (∀ g : Amb n → ℝ, ContDiff ℝ ∞ g →
      entropy (round n) (fun x => (g x)^2) ≤ 2*(∫ x, ‖gradS g x‖^2 ∂round n)) ∧
    ∀ (p₀ : ℝ), 1 < p₀ → ∀ g : Amb n → ℝ, MemLp g (ENNReal.ofReal p₀) (round n) →
      ∀ t ≥ 0,
        eLpNorm (heatApply (kernel n) t g)
          (ENNReal.ofReal (1+(p₀-1)*Real.exp (2*t))) (round n) ≤
            eLpNorm g (ENNReal.ofReal p₀) (round n) := by
  have h : 0 < n := by omega
  exact ⟨fun _ hf => Entropy.log_sobolev h hf,
    fun _ hp _ hf _ ht => Entropy.hypercontractive h hp hf ht⟩

theorem hyper_target {n : ℕ} (hn : 2 ≤ n) : lemma31Target (kernel n) := lemma_3_1 hn

theorem one_three_halves {n : ℕ} (hn : 2 ≤ n) {f : Amb n → ℝ}
    (hf : MemLp f (ENNReal.ofReal (3/2)) (round n)) :
    eLpNorm (heatApply (kernel n) 1 f) 2 (round n) ≤
      eLpNorm f (ENNReal.ofReal (3/2)) (round n) := by
  apply le_trans _ ((lemma_3_1 hn).2 _ (by norm_num : (1:ℝ)<3/2) _ hf 1 zero_le_one)
  apply eLpNorm_le_eLpNorm_of_exponent_le
  have he : (2:ℝ) ≤ 1+(3/2-1)*Real.exp (2*1) := by
    have h := Real.add_one_le_exp (2:ℝ)
    norm_num at h ⊢
    linarith
  simpa using ENNReal.ofReal_le_ofReal he

end YauGap.Paper
