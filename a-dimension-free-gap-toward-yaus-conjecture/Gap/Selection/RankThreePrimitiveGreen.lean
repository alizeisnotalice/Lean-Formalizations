module

public import Gap.Selection.RankThreeHeatJet
public import Gap.Geometry.RankThreeTimePrimitive

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

def rankThreeHeatPrimitiveSingle (hn : 0 < n) (L : ℝ) (V : Amb n → RankThree n) : Amb n → RankThree n :=
  fun x => ∫ l in 0..L,rankThreeRotationHeat hn (Real.toNNReal l) V x

theorem rankThreeHeatPrimitiveSingle_contDiff (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (rankThreeHeatPrimitiveSingle hn L V) := by
  let W (x : Amb n) (A : End n) := rankThreePullback A (V (A x))
  exact YauGap.Recovery.intervalIntegral_rotationHeat_contDiff (f := W) hn hL (rankThreePullback_contDiff_param hV)

theorem rankThreeHeatPrimitive_green (hn : 0 < n) {L : ℝ} (hL₀ : 0 ≤ L)
    {F V : Amb n → RankThree n} (hF : ContDiff ℝ ∞ F) (hV : ContDiff ℝ ∞ V) :
    (∫ x,⟪rankThreeJet (rankThreeHeatPrimitiveSingle hn L F) x,rankThreeJet V x⟫_ℝ ∂round n) =
      roundRankThreePair n F V -
        roundRankThreePair n (rankThreeRotationHeat hn (Real.toNNReal L) F) V := by
  let W l := rankThreeRotationHeat hn (Real.toNNReal l) F
  let G l := rankThreeCasimir (W l)
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := rankThreeRotationHeat_contDiff hn _ hF
  have hWc : Continuous (Function.uncurry W) := rankThreeRotationHeat_joint_continuous hn hF
  have hG : Continuous (Function.uncurry G) := rankThreeCasimir_heat_joint_continuous hn hF
  have hP := rankThreeHeatPrimitiveSingle_contDiff hn hL₀ hF
  change (∫ x,⟪rankThreeJet (rankThreeHeatPrimitiveSingle hn L F) x,rankThreeJet V x⟫_ℝ ∂round n) = _
  have he (Y Z : Amb n → RankThree n) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
      roundRankThreePair n Y (rankThreeHeatD Z) =
        ∫ x,⟪rankThreeJet Y x,rankThreeJet Z x⟫_ℝ ∂round n := by
    rw [roundRankThreePair_comm]
    exact (round_rankThreeJet_green hn hZ hY).trans
      (integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _))
  rw [← he _ _ hP hV]
  change roundRankThreePair n (fun x => ∫ l in 0..L,W l x) (rankThreeHeatD V) = _
  have hDv : Continuous (rankThreeHeatD V) := (rankThreeCasimir_contDiff hV).continuous.neg
  rw [rankThreePair_timeIntegral hL₀ hWc hDv]
  have hx (l : ℝ) :
      roundRankThreePair n (W l) (rankThreeHeatD V) = -roundRankThreePair n (G l) V := by
    have hh := (he _ _ (hW l) hV).trans (round_rankThreeJet_green hn (hW l) hV).symm
    change _ = roundRankThreePair n (rankThreeHeatD (W l)) V at hh
    rw [hh]
    unfold roundRankThreePair rankThreeHeatD
    simp only [map_neg,inner_neg_left,integral_neg,G]
  simp_rw [hx]
  rw [intervalIntegral.integral_neg,← rankThreePair_timeIntegral hL₀ hG hV.continuous]
  have hEq : (fun x => ∫ l in 0..L,G l x) = fun x => W L x - F x :=
    funext (fun y => rankThreeHeat_timeFTC hn hF y hL₀)
  rw [hEq]
  unfold roundRankThreePair
  have h₁ : Integrable (fun x => ⟪W L x,V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hW L).continuous.inner hV.continuous)
  have h₂ : Integrable (fun x => ⟪F x,V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable (hF.continuous.inner hV.continuous)
  simp only [inner_sub_left]
  change -(∫ x, ⟪W L x,V x⟫_ℝ-⟪F x,V x⟫_ℝ ∂round n) =
    (∫ x,⟪F x,V x⟫_ℝ ∂round n) - ∫ x,⟪W L x,V x⟫_ℝ ∂round n
  rw [integral_sub h₁ h₂,neg_sub]

end YauGap.Selection
