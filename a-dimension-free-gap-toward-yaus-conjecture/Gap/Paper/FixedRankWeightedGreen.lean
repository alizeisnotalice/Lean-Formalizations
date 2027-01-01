module

public import Gap.Paper.FixedRankJetGreen

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n k : ℕ}
set_option maxHeartbeats 2000000

/-- Weighted Green identity for the actual rotation generator on three slots. -/
theorem round_fixedRankJet_weighted_green (hn : 0 < n) {V W : Amb n → FixedRank n k}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x,⟪Real.exp (φ x) • fixedRankHeatD V x,
      Real.exp (φ x) • W x⟫_ℝ ∂round n) =
      (∫ x,⟪Real.exp (φ x) • fixedRankJet V x,
        Real.exp (φ x) • fixedRankJet W x⟫_ℝ ∂round n) +
        2*(∫ x,⟪Real.exp (φ x) • fixedRankJet V x,
          Real.exp (φ x) • fixedRankWeightJet φ (W x) x⟫_ℝ ∂round n) := by
  let a := fun x => Real.exp (φ x)
  let P := fun x => Real.exp (2*φ x) • W x
  have hP : ContDiff ℝ ∞ P :=
    (Real.contDiff_exp.comp (contDiff_const.mul hφ)).smul hW
  have hL : (∫ x,⟪a x • fixedRankHeatD V x,
      a x • W x⟫_ℝ ∂round n) =
      ∫ x,⟪fixedRankHeatD V x,P x⟫_ℝ ∂round n := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ⟪a x • fixedRankHeatD V x,
        a x • W x⟫_ℝ =
        ⟪fixedRankHeatD V x,P x⟫_ℝ
      unfold P a
      rw [real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
        ← mul_assoc,← Real.exp_add]
      congr 2
      ring
  rw [hL,round_fixedRankJet_green hn hV hP]
  let B := fun x => ⟪a x • fixedRankJet V x,a x • fixedRankJet W x⟫_ℝ
  let C := fun x => ⟪a x • fixedRankJet V x,a x • fixedRankWeightJet φ (W x) x⟫_ℝ
  have ha : Continuous a := Real.continuous_exp.comp hφ.continuous
  have hJ := ha.smul (fixedRankJet_continuous hV)
  have hB : Integrable B (round n) :=
    (Smoothing.round_param n).integrable (hJ.inner (ha.smul (fixedRankJet_continuous hW)))
  have hC : Integrable C (round n) :=
    (Smoothing.round_param n).integrable (hJ.inner (ha.smul (fixedRankWeightJet_continuous hW.continuous hφ)))
  change _ = (∫ x,B x ∂round n)+2*(∫ x,C x ∂round n)
  rw [← integral_const_mul, ← integral_add hB (hC.const_mul _)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪fixedRankJet V x,fixedRankJet P x⟫_ℝ = B x+2*C x
    have hE := fixedRankJet_exp_mul (contDiff_const.mul hφ : ContDiff ℝ ∞ (fun y => 2*φ y)) hW x
    change fixedRankJet P x = _ at hE
    rw [hE,fixedRankWeightJet_two_smul hφ,real_inner_smul_right,inner_add_right,
      real_inner_smul_right]
    unfold B C a
    simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← Real.exp_add]
    rw [show φ x+φ x = 2*φ x by ring]
    ring

end YauGap.Selection
