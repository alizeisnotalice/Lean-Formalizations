module
public import Gap.Core.Components.Graph
public import Gap.Core.Components.Integrated

/-! # Two scalar estimates with one closed first jet -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving

theorem M15_scalar {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
    (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h > 0, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    ∀ F : ℝ → Amb n → ℝ, (∀ r, ContDiff ℝ ∞ (F r)) →
    Measurable (Function.uncurry F) →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    (∀ r, Real.exp r ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
      B₁ < |V.level (Real.exp r) x| → F r x = 0) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → 0 ≤ N r ∧ DualBound (L r) (F r) (N r)) →
    let U r := primitive hn (L r) (F r)
    let Z r := valueJet (U r)
    Integrable (fun r => scalarFirstEnergy (L r) (U r)) τ ∧
    (∫ r, scalarFirstEnergy (L r) (U r) ∂τ) ≤ 9*(∫ r,(N r)^2 ∂τ) ∧
    ∃ J : Lp (ValueJet n) 2 (round n), J ∈ graph n ∧
      ‖J‖ ≤ C*Real.sqrt (∫ r,(N r)^2 ∂τ) ∧
      ∀ W : Lp (ValueJet n) 2 (round n),
        ⟪J,W⟫_ℝ = ∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂round n ∂τ := by
  obtain ⟨C,hC,hV⟩ := summed_volume hB₁
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim F hF hm τ L hs N hN hDual U Z
  have hA := summed_H1 hn hh hF hm hN hDual
  have hL : Measurable L := measurable_const.mul Real.measurable_exp
  have hL₀ (r : ℝ) : 0 ≤ L r := (mul_pos hh (Real.exp_pos r)).le
  have hU : Measurable (Function.uncurry U) := primitive_measurable hn hL hL₀ hm
  have hu (r : ℝ) : ContDiff ℝ ∞ (U r) := primitive_smooth hn (hL₀ r) (hF r)
  have hZ : StronglyMeasurable (Function.uncurry Z) := valueJet_measurable hU hu
  have hi (r : ℝ) : Integrable (fun x => ‖Z r x‖^2) (round n) :=
    Recovery.round_integrable_of_continuous ((valueJet_cont (hu r)).norm.pow 2)
  have hZ₂ (r : ℝ) : MemLp (Z r) 2 (round n) :=
    memLp_roundSupport (round_support n) (valueJet_cont (hu r))
  have hB := hV n hn V T hT hT₁ h hh hh₁ hLim F hF hs N hN hDual Z hZ hi
    (fun _ _ _ => (valueJet_sq _ _).le)
  refine ⟨hA.1,hA.2,?_⟩
  exact weak_square_time_average_exists hZ₂ (graph n)
    (Submodule.isClosed_topologicalClosure _)
    (ae_of_all _ fun r => graph_mem (hu r))
    (mul_nonneg hC.le (Real.sqrt_nonneg _)) hB

end YauGap.Components
