module
public import Gap.Core.RankOne.CovMeasure
public import Gap.Core.RankOne.SummedVolume
public import Gap.Selection.CommonMovingHeatLevel

/-! # Log-time integrals of a real vector heat primitive and its full covariant derivative -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Recovery

theorem summed_covD {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
    (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h > 0, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    ∀ F : ℝ → Amb n → Amb n, (∀ r, ContDiff ℝ ∞ (F r)) →
    (∀ r, Tangent (F r)) → Measurable (Function.uncurry F) →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    (∀ r, Real.exp r ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
      B₁ < |V.level (Real.exp r) x| → F r x = 0) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → 0 ≤ N r ∧ DualBound (L r) (F r) (N r)) →
    let U r := primitive hn (L r) (F r)
    let Z r := derivative (U r)
    ∀ W : Amb n → TensorCoordinates n, StronglyMeasurable W →
      Integrable (fun x => ‖W x‖^2) (round n) →
      Integrable (fun r => ∫ x,⟪Z r x,W x⟫_ℝ ∂round n) τ ∧
      |∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂round n ∂τ| ≤
        C*Real.sqrt (∫ r,(N r)^2 ∂τ)*Real.sqrt (∫ x,‖W x‖^2 ∂round n) := by
  obtain ⟨C,hC,hV⟩ := summed_volume hB₁
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim F hF htan hm τ L hs N hN hDual U Z W hW hW₂
  have hL : Measurable L := measurable_const.mul Real.measurable_exp
  have hL₀ (r : ℝ) : 0 ≤ L r := (mul_pos hh (Real.exp_pos r)).le
  have hU : Measurable (Function.uncurry U) := primitive_measurable hn hL hL₀ hm
  have hu (r : ℝ) : ContDiff ℝ ∞ (U r) := primitive_smooth hn (hL₀ r) (hF r)
  have hZ : StronglyMeasurable (Function.uncurry Z) := (derivative_measurable hU hu).stronglyMeasurable
  have hi (r : ℝ) : Integrable (fun x => ‖Z r x‖^2) (round n) :=
    round_integrable_of_continuous ((derivative_continuous (hu r)).norm.pow 2)
  refine hV n hn V T hT hT₁ h hh hh₁ hLim F hF htan hs N hN hDual Z hZ hi ?_ W hW hW₂
  intro r x _
  exact le_add_of_nonneg_left (sq_nonneg _)


theorem summed_value {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
    (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h > 0, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    ∀ F : ℝ → Amb n → Amb n, (∀ r, ContDiff ℝ ∞ (F r)) →
    (∀ r, Tangent (F r)) → Measurable (Function.uncurry F) →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    (∀ r, Real.exp r ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
      B₁ < |V.level (Real.exp r) x| → F r x = 0) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → 0 ≤ N r ∧ DualBound (L r) (F r) (N r)) →
    let U r := primitive hn (L r) (F r)
    let Z r := U r
    ∀ W : Amb n → Amb n, StronglyMeasurable W →
      Integrable (fun x => ‖W x‖^2) (round n) →
      Integrable (fun r => ∫ x,⟪Z r x,W x⟫_ℝ ∂round n) τ ∧
      |∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂round n ∂τ| ≤
        C*Real.sqrt (∫ r,(N r)^2 ∂τ)*Real.sqrt (∫ x,‖W x‖^2 ∂round n) := by
  obtain ⟨C,hC,hV⟩ := summed_volume hB₁
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim F hF htan hm τ L hs N hN hDual U Z W hW hW₂
  have hL : Measurable L := measurable_const.mul Real.measurable_exp
  have hL₀ (r : ℝ) : 0 ≤ L r := (mul_pos hh (Real.exp_pos r)).le
  have hU : Measurable (Function.uncurry U) := primitive_measurable hn hL hL₀ hm
  have hu (r : ℝ) : ContDiff ℝ ∞ (U r) := primitive_smooth hn (hL₀ r) (hF r)
  have hZ : StronglyMeasurable (Function.uncurry Z) := hU.stronglyMeasurable
  have hi (r : ℝ) : Integrable (fun x => ‖Z r x‖^2) (round n) :=
    round_integrable_of_continuous (((hu r).continuous).norm.pow 2)
  refine hV n hn V T hT hT₁ h hh hh₁ hLim F hF htan hs N hN hDual Z hZ hi ?_ W hW hW₂
  intro r x _
  exact le_add_of_nonneg_right (sq_nonneg _)

end YauGap.RankOne
