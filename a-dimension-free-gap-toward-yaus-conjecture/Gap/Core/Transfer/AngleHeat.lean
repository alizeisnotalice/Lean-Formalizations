module
public import Gap.Core.Transfer.ProjectedHeat

/-! # Positivity of the mixed normal angle for the same heat law -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem complement_norm (hn : 0 < n) (h : SmoothPair ρ A) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) : ‖Geometry.tensorCoordinates (complement A x)‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact complement_hsSq_le_one hn hx (h.2.2.2 x hx).2.1

theorem heat_norm (hn : 0 < n) (t : NNReal) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) (h0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖Geometry.tensorCoordinates (tensorRotationHeat hn t (roundChargeTensor ρ A w) x)‖ ≤
      scalarRotationHeat hn t (ρ*w) x := by
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let T := roundChargeTensor ρ A w
  have ht := (normal_symmetric hn h hw).smooth.continuous
  let μ := tensorHeatLaw n hn t
  have hi : Integrable (fun g => J (rotateTensor g T x)) μ :=
    (J.continuous.comp (continuous_rotateTensor ht x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ‖J (∫ g, rotateTensor g T x ∂μ)‖ ≤ _
  rw [← J.integral_comp_comm (rotateTensor_integrable hn t ht x)]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono hi.norm
  · have hc : Continuous (fun g : TensorRotationGroup n => (ρ*w) ((g : End n) x)) :=
      (h.1.continuous.mul hw.continuous).comp (continuous_subtypeVal.clm_apply continuous_const)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro g
    let y := (g : End n) x
    have hy : ‖y‖ = Real.sqrt n := by rw [show y = (g : End n) x from rfl,Unitary.norm_map,hx]
    have h1 : ‖J (rotateTensor g T x)‖ = ‖J (T y)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsSq_rotateTensor g T x)
    change ‖J (rotateTensor g T x)‖ ≤ ρ y * w y
    rw [h1,show T y = (ρ y*w y) • complement A y from rfl,map_smul,norm_smul]
    have hp := mul_nonneg (h.2.2.2 y hy).1.le (h0 y hy)
    rw [Real.norm_of_nonneg hp]
    exact mul_le_of_le_one_right hp (complement_norm hn h hy)

theorem heat_angle_pos (hn : 0 < n) (t : NNReal) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) (h0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 ≤ angle A (tensorRotationHeat hn t (roundChargeTensor ρ A w))
      (scalarRotationHeat hn t (ρ*w)) x := by
  apply sub_nonneg.mpr
  apply ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
  exact (mul_le_of_le_one_left (norm_nonneg _) (complement_norm hn h hx)).trans
    (heat_norm hn t h hw h0 hx)

end YauGap.Transfer
