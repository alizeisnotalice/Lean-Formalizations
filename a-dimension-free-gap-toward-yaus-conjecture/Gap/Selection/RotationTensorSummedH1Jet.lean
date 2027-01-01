module

public import Gap.Selection.RotationTensorSummedLevelHeat
public import Gap.Selection.WeakSquareTimeAverage

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

/-- The (L^2) closure of actual smooth value and Lie-derivative jets at
scale one, used for the weak sum. -/
def tensorRoundH1JetClosure (n : ℕ) : Submodule ℝ (Lp (TensorValueJet n) 2 (round n)) :=
  (Submodule.span ℝ (Set.range (fun U : {f : Amb n → End n // ContDiff ℝ ∞ f} =>
    let Z := tensorScaledCutJet 1 (fun _ => 1) U.val
    (memLp_roundSupport (round_support n)
      (tensorScaledCutJet_continuous 1 continuous_const U.property)).toLp Z))).topologicalClosure

theorem tensorRoundH1JetClosure_mem {U : Amb n → End n} (hU : ContDiff ℝ ∞ U) :
    let Z := tensorScaledCutJet 1 (fun _ => 1) U
    (memLp_roundSupport (round_support n)
      (tensorScaledCutJet_continuous 1 continuous_const hU)).toLp Z ∈ tensorRoundH1JetClosure n := by
  intro Z
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨⟨U,hU⟩,rfl⟩

theorem tensor_summed_heat_level_H1 {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
    (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h > 0, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    ∀ F : ℝ → Amb n → End n, (∀ r, ContDiff ℝ ∞ (F r)) →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    (∀ r, Real.exp r ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
      B₁ < |V.level (Real.exp r) x| → F r x = 0) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → 0 ≤ N r ∧ TensorDualBound (L r) (F r) (N r)) →
    let U r := tensorHeatPrimitive hn (L r) (F r)
    let Z r := tensorScaledCutJet 1 (fun _ => 1) (U r)
    AEStronglyMeasurable (fun r => (tensorRoundH1 (L r) (U r))^2) τ →
    StronglyMeasurable (Function.uncurry Z) →
    (∫ r,(tensorRoundH1 (L r) (U r))^2 ∂τ) ≤ 9*(∫ r,(N r)^2 ∂τ) ∧
    ∃ J : Lp (TensorValueJet n) 2 (round n), J ∈ tensorRoundH1JetClosure n ∧
      ‖J‖ ≤ C*Real.sqrt (∫ r,(N r)^2 ∂τ) ∧
      ∀ W : Lp (TensorValueJet n) 2 (round n),
        ⟪J,W⟫_ℝ = ∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂round n ∂τ := by
  obtain ⟨C,hC,hSum⟩ := tensor_summed_heat_level_jet hB₁
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim F hF τ L hSupport N hN hDual U Z hHum hZ
  have h := hSum n hn V T hT hT₁ h hh hh₁ hLim F hF hSupport N hN hDual hHum hZ
  refine ⟨h.1,?_⟩
  have hsU (r : ℝ) : ContDiff ℝ ∞ (U r) :=
    tensorHeatPrimitive_smooth hn (mul_nonneg hh.le (Real.exp_nonneg _)) (hF r)
  have hZc (r : ℝ) : Continuous (Z r) := tensorScaledCutJet_continuous 1 continuous_const (hsU r)
  have hZ2 (r : ℝ) : MemLp (Z r) 2 (round n) := memLp_roundSupport (round_support n) (hZc r)
  exact weak_square_time_average_exists hZ2 (tensorRoundH1JetClosure n)
    (Submodule.isClosed_topologicalClosure _)
    (ae_of_all _ fun r => tensorRoundH1JetClosure_mem (hsU r))
    (mul_nonneg hC.le (Real.sqrt_nonneg _)) h.2

end YauGap.Selection
