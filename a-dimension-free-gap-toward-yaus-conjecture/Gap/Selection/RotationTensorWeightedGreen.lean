module

public import Gap.Selection.RotationTensorJetGreen

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

/-- Weighted Green identity for the actual rotation generator on two slots. -/
theorem round_rotationTensorJet_weighted_green (hn : 0 < n) {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x,⟪Real.exp (φ x) • Geometry.tensorCoordinates (tensorHeatD V x),
      Real.exp (φ x) • Geometry.tensorCoordinates (W x)⟫_ℝ ∂round n) =
      (∫ x,⟪Real.exp (φ x) • rotationTensorJet V x,
        Real.exp (φ x) • rotationTensorJet W x⟫_ℝ ∂round n) +
        2*(∫ x,⟪Real.exp (φ x) • rotationTensorJet V x,
          Real.exp (φ x) • rotationTensorWeightJet φ (W x) x⟫_ℝ ∂round n) := by
  let a := fun x => Real.exp (φ x)
  let P := fun x => Real.exp (2*φ x) • W x
  have hP : ContDiff ℝ ∞ P :=
    (Real.contDiff_exp.comp (contDiff_const.mul hφ)).smul hW
  have hL : (∫ x,⟪a x • Geometry.tensorCoordinates (tensorHeatD V x),
      a x • Geometry.tensorCoordinates (W x)⟫_ℝ ∂round n) =
      ∫ x,⟪Geometry.tensorCoordinates (tensorHeatD V x),Geometry.tensorCoordinates (P x)⟫_ℝ ∂round n := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ⟪a x • Geometry.tensorCoordinates (tensorHeatD V x),
        a x • Geometry.tensorCoordinates (W x)⟫_ℝ =
        ⟪Geometry.tensorCoordinates (tensorHeatD V x),Geometry.tensorCoordinates (P x)⟫_ℝ
      unfold P a
      rw [map_smul,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
        ← mul_assoc,← Real.exp_add]
      congr 2
      ring
  rw [hL,round_rotationTensorJet_green hn hV hP]
  let B := fun x => ⟪a x • rotationTensorJet V x,a x • rotationTensorJet W x⟫_ℝ
  let C := fun x => ⟪a x • rotationTensorJet V x,a x • rotationTensorWeightJet φ (W x) x⟫_ℝ
  have ha : Continuous a := Real.continuous_exp.comp hφ.continuous
  have hJ := ha.smul (rotationTensorJet_continuous hV)
  have hB : Integrable B (round n) :=
    (Smoothing.round_param n).integrable (hJ.inner (ha.smul (rotationTensorJet_continuous hW)))
  have hC : Integrable C (round n) :=
    (Smoothing.round_param n).integrable (hJ.inner (ha.smul (rotationTensorWeightJet_continuous hW.continuous hφ)))
  change _ = (∫ x,B x ∂round n)+2*(∫ x,C x ∂round n)
  rw [← integral_const_mul, ← integral_add hB (hC.const_mul _)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪rotationTensorJet V x,rotationTensorJet P x⟫_ℝ = B x+2*C x
    have hE := rotationTensorJet_exp_mul (contDiff_const.mul hφ : ContDiff ℝ ∞ (fun y => 2*φ y)) hW x
    change rotationTensorJet P x = _ at hE
    rw [hE,rotationTensorWeightJet_two_smul hφ,real_inner_smul_right,inner_add_right,
      real_inner_smul_right]
    unfold B C a
    simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← Real.exp_add]
    rw [show φ x+φ x = 2*φ x by ring]
    ring

end YauGap.Selection
