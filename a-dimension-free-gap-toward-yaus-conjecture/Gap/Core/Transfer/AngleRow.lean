module
public import Gap.Core.Transfer.Instant
public import Gap.Endpoint.StressCenterAngle

/-! # The operator angular density as a single row of the joint rotation law -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def tangentLoss (A : Amb n → End n) (x : Amb n) (g : TensorRotationGroup n) : ℝ :=
  1 - ⟪Geometry.tensorCoordinates (complement A x),
    Geometry.tensorCoordinates (rotateTensor g (complement A) x)⟫_ℝ

theorem continuous_loss (h : SmoothPair ρ A) :
    Continuous (Function.uncurry (tangentLoss A)) := by
  have hB : Continuous (complement A) := continuous_proj.sub h.2.1.continuous
  have hG : Continuous (fun p : Amb n × TensorRotationGroup n => (p.2 : End n)) :=
    continuous_subtypeVal.comp continuous_snd
  have hT := (Geometry.tensorCoordinates (n := n)).continuous_of_finiteDimensional
  have hR := (((ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hG).mul
    (hB.comp (hG.clm_apply continuous_fst))).mul hG
  exact continuous_const.sub ((hT.comp (hB.comp continuous_fst)).inner (hT.comp hR))

theorem rotate_charge (g : TensorRotationGroup n) (x : Amb n) :
    rotateTensor g (roundChargeTensor ρ A w) x =
      (ρ*w) ((g : End n) x) • rotateTensor g (complement A) x := by
  ext1 v
  change (star g : End n) ((ρ*w) ((g : End n) x) •
    complement A ((g : End n) x) ((g : End n) v)) = _
  rw [map_smul]
  rfl

theorem rotation_weight_int (hn : 0 < n) (l : ℝ) (h : SmoothPair ρ A)
    (hw : Measurable w) (hb : Bounded M w) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Integrable (fun g : TensorRotationGroup n => (ρ*w) ((g : End n) x))
      (tensorHeatLaw n hn l.toNNReal) := by
  have hR : Continuous (fun g : TensorRotationGroup n => (g : End n) x) :=
    continuous_subtypeVal.clm_apply continuous_const
  have hD := h.1.continuous.comp hR
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  apply Integrable.of_bound (hD.measurable.mul (hw.comp hR.measurable)).aestronglyMeasurable (C*M)
  apply ae_of_all
  intro g
  have h1 : ‖w ((g : End n) x)‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact hb _ (by rw [Unitary.norm_map,hx])
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (hC g (mem_univ _)) h1 (norm_nonneg _) ((norm_nonneg _).trans (hC g (mem_univ _)))

theorem angle_row (hn : 0 < n) (l : ℝ) (h : SmoothPair ρ A)
    (hw : Measurable w) (hb : Bounded M w) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    heatAngle hn l ρ A w x =
      ∫ g : TensorRotationGroup n, (ρ*w) ((g : End n) x) * tangentLoss A x g
        ∂tensorHeatLaw n hn l.toNNReal := by
  let J := (innerSL ℝ (Geometry.tensorCoordinates (complement A x))).comp
    Geometry.tensorCoordinates.toContinuousLinearMap
  let μ := tensorHeatLaw n hn l.toNNReal
  let V := roundChargeTensor ρ A w
  have hi := rotation_weight_int hn l h hw hb hx
  have hU : Continuous (fun g : TensorRotationGroup n => rotateTensor g (complement A) x) :=
    continuous_rotateTensor (continuous_proj.sub h.2.1.continuous) x
  have hV : Integrable (fun g => rotateTensor g V x) μ := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hU.continuousOn)
    simp only [V,rotate_charge]
    exact hi.smul_bdd C hU.aestronglyMeasurable (ae_of_all _ fun g => hC g (mem_univ _))
  change (∫ g : TensorRotationGroup n, (ρ*w) ((g : End n) x) ∂μ) -
    J (∫ g, rotateTensor g V x ∂μ) = _
  rw [← J.integral_comp_comm hV,← integral_sub hi (J.integrable_comp hV)]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  dsimp only
  rw [show rotateTensor g V x = _ from rotate_charge (ρ := ρ) (A := A) (w := w) g x,
    map_smul,smul_eq_mul,tangentLoss,mul_sub,mul_one]
  rfl

end YauGap.Transfer
