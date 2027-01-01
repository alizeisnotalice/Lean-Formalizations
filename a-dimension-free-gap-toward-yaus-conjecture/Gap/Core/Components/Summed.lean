module
public import Gap.Core.Components.Local

/-! # Integrated scalar first jets against a fixed square integrable test -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

local notation "tc" => Geometry.tensorCoordinates
open YauGap.Recovery
open scoped Interval
theorem summed_volume {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
    (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h > 0, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    ∀ F : ℝ → Amb n → ℝ, (∀ r, ContDiff ℝ ∞ (F r)) →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    (∀ r, Real.exp r ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
      B₁ < |V.level (Real.exp r) x| → F r x = 0) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → 0 ≤ N r ∧ DualBound (L r) (F r) (N r)) →
    let U r := primitive hn (L r) (F r)

    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Z : ℝ → Amb n → E), StronglyMeasurable (Function.uncurry Z) →
    (∀ r, Integrable (fun x => ‖Z r x‖^2) (round n)) →
    (∀ r x, ‖x‖ = Real.sqrt n → ‖Z r x‖^2 ≤ volumeCost (U r) x) →
    ∀ W : Amb n → E, StronglyMeasurable W →
      Integrable (fun x => ‖W x‖^2) (round n) →
      Integrable (fun r => ∫ x,⟪Z r x,W x⟫_ℝ ∂round n) τ ∧
      |∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂round n ∂τ| ≤
        C*Real.sqrt (∫ r,(N r)^2 ∂τ)*Real.sqrt (∫ x,‖W x‖^2 ∂round n) := by
  let B := max B₁ (Real.log 2)
  have hB : 0 ≤ B := hB₁.trans (le_max_left _ _)
  obtain ⟨D,c,hD,hc,hJet⟩ := local_volume_bound hB
  refine ⟨RankOne.bandConstant D c,RankOne.bandConstant_pos hD,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim F hF τ L hSupport N hN hDual U
  intro E _ _ _ _ Z hZ hi hz W hW hW₂
  have hTU : 2*T ≤ V.limit := by nlinarith only [mul_nonneg hh.le hT.le,hLim]
  apply RankOne.sum_level_test V hTU (show Real.log 2 ≤ B from le_max_right _ _) hD hc hZ hi hW hW₂ hN
  intro r hr j
  have hR : 0 < Real.exp r := Real.exp_pos _
  have hLr : 0 < L r := mul_pos hh hR
  have hL : L r ≤ Real.exp r := mul_le_of_le_one_left hR.le hh₁
  have hTL : 2*(Real.exp r+L r) ≤ V.limit := by
    have hp := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*(1+h) by positivity)
    change 2*(Real.exp r+h*Real.exp r) ≤ _
    nlinarith only [hp,hLim]
  have hF₁ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (hf : B < |V.level (Real.exp r) x|) : F r x = 0 :=
    hSupport r hr x hx ((le_max_left _ _).trans_lt hf)
  have hAt := hJet n hn V _ hR _ hLr hL (hr.trans hT₁) hTL ((j:ℝ)*Real.log 2) (F r) (hF r)
    hF₁ (N r) (hDual r hr).1 (hDual r hr).2
  apply le_trans _ hAt
  have hI := round_integrable_of_continuous (volumeCost_cont (primitive_smooth hn hLr.le (hF r)))
  exact integral_mono_ae (hi r).integrableOn hI.integrableOn
    ((ae_restrict_of_ae (round_support n)).mono (hz r))

end YauGap.Components
