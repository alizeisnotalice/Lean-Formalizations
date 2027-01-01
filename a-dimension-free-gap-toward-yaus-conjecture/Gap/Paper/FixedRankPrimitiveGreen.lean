module

public import Gap.Paper.FixedRankHeatJet
public import Gap.Paper.FixedRankTimePair

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

def fixedRankHeatPrimitiveSingle (hn : 0 < n) (L : ℝ) (V : Amb n → FixedRank n rank) : Amb n → FixedRank n rank :=
  fun x => ∫ l in 0..L,fixedRankRotationHeat hn (Real.toNNReal l) V x

theorem fixedRankHeatPrimitiveSingle_contDiff (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fixedRankHeatPrimitiveSingle hn L V) := by
  let W (x : Amb n) (A : End n) := fixedRankPullback A (V (A x))
  exact YauGap.Recovery.intervalIntegral_rotationHeat_contDiff (f := W) hn hL (fixedRankPullback_contDiff_param hV)

theorem fixedRankHeatPrimitive_green (hn : 0 < n) {L : ℝ} (hL₀ : 0 ≤ L)
    {F V : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F) (hV : ContDiff ℝ ∞ V) :
    (∫ x,⟪fixedRankJet (fixedRankHeatPrimitiveSingle hn L F) x,fixedRankJet V x⟫_ℝ ∂round n) =
      roundFixedRankPair n F V -
        roundFixedRankPair n (fixedRankRotationHeat hn (Real.toNNReal L) F) V := by
  let W l := fixedRankRotationHeat hn (Real.toNNReal l) F
  let G l := fixedRankCasimir (W l)
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := fixedRankRotationHeat_contDiff hn _ hF
  have hWc : Continuous (Function.uncurry W) := fixedRankRotationHeat_joint_continuous hn hF
  have hG : Continuous (Function.uncurry G) := fixedRankCasimir_heat_joint_continuous hn hF
  have hP := fixedRankHeatPrimitiveSingle_contDiff hn hL₀ hF
  change (∫ x,⟪fixedRankJet (fixedRankHeatPrimitiveSingle hn L F) x,fixedRankJet V x⟫_ℝ ∂round n) = _
  have he (Y Z : Amb n → FixedRank n rank) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
      roundFixedRankPair n Y (fixedRankHeatD Z) =
        ∫ x,⟪fixedRankJet Y x,fixedRankJet Z x⟫_ℝ ∂round n := by
    rw [roundFixedRankPair_comm]
    exact (round_fixedRankJet_green hn hZ hY).trans
      (integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _))
  rw [← he _ _ hP hV]
  change roundFixedRankPair n (fun x => ∫ l in 0..L,W l x) (fixedRankHeatD V) = _
  have hDv : Continuous (fixedRankHeatD V) := (fixedRankCasimir_contDiff hV).continuous.neg
  rw [fixedRankPair_timeIntegral hL₀ hWc hDv]
  have hx (l : ℝ) :
      roundFixedRankPair n (W l) (fixedRankHeatD V) = -roundFixedRankPair n (G l) V := by
    have hh := (he _ _ (hW l) hV).trans (round_fixedRankJet_green hn (hW l) hV).symm
    change _ = roundFixedRankPair n (fixedRankHeatD (W l)) V at hh
    rw [hh]
    unfold roundFixedRankPair fixedRankHeatD
    simp only [map_neg,inner_neg_left,integral_neg,G]
  simp_rw [hx]
  rw [intervalIntegral.integral_neg,← fixedRankPair_timeIntegral hL₀ hG hV.continuous]
  have hEq : (fun x => ∫ l in 0..L,G l x) = fun x => W L x - F x :=
    funext (fun y => fixedRankHeat_timeFTC hn hF y hL₀)
  rw [hEq]
  unfold roundFixedRankPair
  have h₁ : Integrable (fun x => ⟪W L x,V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hW L).continuous.inner hV.continuous)
  have h₂ : Integrable (fun x => ⟪F x,V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable (hF.continuous.inner hV.continuous)
  simp only [inner_sub_left]
  change -(∫ x, ⟪W L x,V x⟫_ℝ-⟪F x,V x⟫_ℝ ∂round n) =
    (∫ x,⟪F x,V x⟫_ℝ ∂round n) - ∫ x,⟪W L x,V x⟫_ℝ ∂round n
  rw [integral_sub h₁ h₂,neg_sub]

end YauGap.Selection
