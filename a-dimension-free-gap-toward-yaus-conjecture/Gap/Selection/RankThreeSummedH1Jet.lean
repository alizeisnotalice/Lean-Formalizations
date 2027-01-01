module

public import Gap.Selection.RankThreeSummedLevelHeat
public import Gap.Selection.WeakSquareTimeAverage

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

/-- The (L^2) closure of actual smooth value and Lie-derivative jets at
scale one, used for the weak sum. -/
def rankThreeRoundH1JetClosure (n : ℕ) : Submodule ℝ (Lp (RankThreeValueJet n) 2 (round n)) :=
  (Submodule.span ℝ (Set.range (fun U : {f : Amb n → RankThree n // ContDiff ℝ ∞ f} =>
    let Z := rankThreeScaledCutJet 1 (fun _ => 1) U.val
    (memLp_roundSupport (round_support n)
      (rankThreeScaledCutJet_continuous 1 continuous_const U.property)).toLp Z))).topologicalClosure

theorem rankThreeRoundH1JetClosure_mem {U : Amb n → RankThree n} (hU : ContDiff ℝ ∞ U) :
    let Z := rankThreeScaledCutJet 1 (fun _ => 1) U
    (memLp_roundSupport (round_support n)
      (rankThreeScaledCutJet_continuous 1 continuous_const hU)).toLp Z ∈ rankThreeRoundH1JetClosure n := by
  intro Z
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨⟨U,hU⟩,rfl⟩

theorem rankThree_summed_heat_level_H1 {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
    (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h > 0, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    ∀ F : ℝ → Amb n → RankThree n, (∀ r, ContDiff ℝ ∞ (F r)) →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    (∀ r, Real.exp r ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
      B₁ < |V.level (Real.exp r) x| → F r x = 0) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → 0 ≤ N r ∧ RankThreeDualBound (L r) (F r) (N r)) →
    let U r := rankThreeHeatPrimitiveSingle hn (L r) (F r)
    let Z r := rankThreeScaledCutJet 1 (fun _ => 1) (U r)
    AEStronglyMeasurable (fun r => (rankThreeRoundH1 (L r) (U r))^2) τ →
    StronglyMeasurable (Function.uncurry Z) →
    (∫ r,(rankThreeRoundH1 (L r) (U r))^2 ∂τ) ≤ 9*(∫ r,(N r)^2 ∂τ) ∧
    ∃ J : Lp (RankThreeValueJet n) 2 (round n), J ∈ rankThreeRoundH1JetClosure n ∧
      ‖J‖ ≤ C*Real.sqrt (∫ r,(N r)^2 ∂τ) ∧
      ∀ W : Lp (RankThreeValueJet n) 2 (round n),
        ⟪J,W⟫_ℝ = ∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂round n ∂τ := by
  obtain ⟨C,hC,hSum⟩ := rankThree_summed_heat_level_jet hB₁
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim F hF τ L hSupport N hN hDual U Z hHum hZ
  have h := hSum n hn V T hT hT₁ h hh hh₁ hLim F hF hSupport N hN hDual hHum hZ
  refine ⟨h.1,?_⟩
  have hsU (r : ℝ) : ContDiff ℝ ∞ (U r) :=
    rankThreeHeatPrimitiveSingle_contDiff hn (mul_nonneg hh.le (Real.exp_nonneg _)) (hF r)
  have hZc (r : ℝ) : Continuous (Z r) := rankThreeScaledCutJet_continuous 1 continuous_const (hsU r)
  have hZ2 (r : ℝ) : MemLp (Z r) 2 (round n) := memLp_roundSupport (round_support n) (hZc r)
  exact weak_square_time_average_exists hZ2 (rankThreeRoundH1JetClosure n)
    (Submodule.isClosed_topologicalClosure _)
    (ae_of_all _ fun r => rankThreeRoundH1JetClosure_mem (hsU r))
    (mul_nonneg hC.le (Real.sqrt_nonneg _)) h.2

end YauGap.Selection
