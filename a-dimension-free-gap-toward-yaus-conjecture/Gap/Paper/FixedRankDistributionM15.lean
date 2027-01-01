module

public import Gap.Paper.FixedRankDistributionSummedHeat
public import Gap.Selection.WeakSquareTimeAverage
public import Gap.Selection.LocalizedHeatJetOccupation
public import Gap.Selection.ActualDyadicPartition

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankDistribution_summed_level_heat_energy {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ Y : (r : ℝ) → fixedRankSobolevSpace n rank (L r),
    (∀ r, Real.exp r ≤ T →
      FixedRankDistributionSupported (Y r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B₁}) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → ‖Y r‖ ≤ N r) →
    let U r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hL r).le (Y r)
    AEStronglyMeasurable (fun r => ‖U r‖^2) τ →
    ∀ Z : ℝ → Amb n → FixedRankValueJet n rank, StronglyMeasurable (Function.uncurry Z) →
    (∀ r, Z r =ᵐ[round n] scaleFirstSquare (Real.sqrt (L r)) (U r).val) →
    ∃ J : Lp (FixedRankValueJet n rank) 2 (round n), J ∈ fixedRankRoundH1JetClosure n rank ∧
      (∫ r,‖U r‖^2 ∂τ)+‖J‖^2 ≤ C*(∫ r,(N r)^2 ∂τ) ∧
      (∀ W : Lp (FixedRankValueJet n rank) 2 (round n),
        ⟪J,W⟫_ℝ = ∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂round n ∂τ) ∧
      ∀ W : Amb n → FixedRankValueJet n rank, StronglyMeasurable W → Integrable (fun x => ‖W x‖^2) (round n) →
        Integrable (fun r => ∫ x,⟪Z r x,W x⟫_ℝ ∂round n) τ := by
  obtain ⟨C,hC,hEstimate⟩ := fixedRankDistribution_summed_level_heat (rank:=rank) hB₁
  refine ⟨9+C^2,by positivity,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim τ L hL Y hY N hN hDual U hHum Z hZ hZeq
  obtain ⟨hu,J,hJ,hJn,hPair,hI⟩ := hEstimate n hn V T hT hT₁ h hh hh₁ hLim Y hY N hN hDual hHum Z hZ hZeq
  refine ⟨J,hJ,?_,hPair,hI⟩
  have hN₀ : 0 ≤ ∫ r,(N r)^2 ∂τ := integral_nonneg fun _ => sq_nonneg _
  have hSq := pow_le_pow_left₀ (norm_nonneg J) hJn 2
  rw [mul_pow,Real.sq_sqrt hN₀] at hSq
  exact (add_le_add hu hSq).trans_eq (by ring)

end YauGap.Selection
