module

public import Gap.Moving.ActualAngularScalarBound
public import Gap.Moving.WeakNormalDefect
public import Gap.Core.Comparison.MovingError

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Selection YauGap.Geometry YauGap.Comparison YauGap.Transfer

/-- At zero heat time the exact angular form equals the normal defect
pairing, also for two bounded Borel charges. -/
theorem actual_rotation_angle_zero {n : ℕ} {ρ F W : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (hF : Charge F) (hW : Charge W) :
    RoundNormal.angularI n hn ρ A 0 (F ∘ radial n) (W ∘ radial n) =
      ∫ x, (ρ x*F x)*(ρ x*W x)*(1-hsSq (complement A x)) ∂round n := by
  have hO := tangent_obs hn h
  have h₁ := (onAngles_eq (F := F) (W := W) hn h 0).1
  rw [← h₁,actual_angular_rotation_integral hn p h 0 hO hF hW,Real.toNNReal_zero,
    tensorHeatLaw_zero hn,Measure.prod_dirac,
    integral_map measurable_prodMk_right.aemeasurable
      (signed_measurable ((rho_charge p h).mul hF) ((rho_charge p h).mul hW) hO).aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change signedPair (ρ*F) (ρ*W) (tangentLoss A) (x,1) = _
    unfold signedPair tangentLoss
    change (ρ x*F x)*(ρ (((1 : TensorRotationGroup n) : End n) x)*
      W (((1 : TensorRotationGroup n) : End n) x))*(1-
      ⟪Geometry.tensorCoordinates (complement A x),Geometry.tensorCoordinates (rotateTensor 1 (complement A) x)⟫_ℝ) = _
    have hr : rotateTensor (1 : TensorRotationGroup n) (complement A) x = complement A x := by
      simp [rotateTensor]
    rw [hr]
    simp only [OneMemClass.coe_one,real_inner_self_eq_norm_sq,hsSq]
    rfl

/-- Bounded nonnegative Borel charge products are integrable against the
physical defect weight. -/
theorem angularDefect_integrable {n : ℕ} {ρ G H : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (h : SmoothPair ρ A) (p : RoundDensityBounds ρ) (hG : Charge G) (hH : Charge H) :
    Integrable (fun x => (ρ x*G x)*(ρ x*H x)*(1-hsSq (complement A x))) (round n) := by
  let f := ρ*G
  let g := ρ*H
  let d := fun x => 1-hsSq (complement A x)
  have hf : Charge f := (rho_charge p h).mul hG
  have hg : Charge g := (rho_charge p h).mul hH
  obtain ⟨F,hF⟩ := (hf.mul hg).bdd
  have hC : Continuous (fun x => Geometry.tensorCoordinates (complement A x)) :=
    (LinearMap.continuous_of_finiteDimensional Geometry.tensorCoordinates).comp (continuous_complement h.2.1.continuous)
  have hD : Continuous (fun x => hsSq (complement A x)) := hC.norm.pow 2
  have hd : Continuous d := continuous_const.sub hD
  have hm : Measurable (fun x => (f*g) x*d x) := (hf.mul hg).meas.mul hd.measurable
  change Integrable (fun x => (f*g) x*d x) (round n)
  apply Integrable.of_bound hm.aestronglyMeasurable F
  filter_upwards [round_support n] with x hx
  have h₀ : 0 ≤ d x := sub_nonneg.mpr (complement_hsSq_le_one hn hx (h.2.2.2 x hx).2.1)
  have h₁ : d x ≤ 1 := sub_le_self _ (sq_nonneg _)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg h₀]
  exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans (hF x hx)

end YauGap.Moving
