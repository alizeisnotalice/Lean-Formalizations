module
public import Gap.Core.Components.Metric

/-! # Scalar gradients from the rotation derivative with no dimensional loss -/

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

theorem lift_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lift f) := hf.smul contDiff_const

theorem lie_lift (K : End n) (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    tensorLieDerivative K (lift f) x = fderiv ℝ f x (K x) • normalizedId n := by
  have he : tensorLieDerivative K (fun _ => normalizedId n) x = 0 := by
    simp [tensorLieDerivative, normalizedId]
    apply sub_eq_zero.mpr
    ext1 v
    change (Real.sqrt ((n:ℝ)+2))⁻¹ • K v = K ((Real.sqrt ((n:ℝ)+2))⁻¹ • v)
    rw [map_smul]
  unfold lift
  have hz : f x • (0 : End n) = 0 := by
    ext1 v
    exact smul_zero (f x)
  rw [tensorLieDerivative_scalar_mul K hf contDiff_const,he,hz,add_zero]

theorem lie_part (K : End n) (hU : ContDiff ℝ ∞ U) (x : Amb n) :
    fderiv ℝ (scalarPart n ∘ U) x (K x) = scalarPart n (tensorLieDerivative K U x) := by
  have h1 := hU.differentiable (by simp) x
  rw [fderiv_comp x (scalarPart n).differentiableAt h1,
    (scalarPart n).fderiv,tensorLieDerivative,map_sub,map_add,scalarPart_comm (U x) K,
    add_sub_cancel_right]
  rfl

theorem rotation_sq (U : Amb n → End n) (x : Amb n) :
    ‖rotationTensorJet U x‖^2 = (1/(2*(n:ℝ))) *
    ∑ i : RotationPlanes n, hsSq (tensorLieDerivative (coordinateKilling i) U x) := by
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖Real.sqrt (1/(2*(n:ℝ))) • tc (tensorLieDerivative (coordinateKilling i) U x)‖^2 = _
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (by positivity)]
  rfl

theorem lift_jet (hn : 0 < n) (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖rotationTensorJet (lift f) x‖^2 = ‖gradS f x‖^2 := by
  rw [rotation_sq,← coordinateKilling_scalar_energy hn f hx]
  simp_rw [lie_lift _ hf,id_sq]

theorem part_jet (hn : 0 < n) (hU : ContDiff ℝ ∞ U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖gradS (scalarPart n ∘ U) x‖^2 ≤ ‖rotationTensorJet U x‖^2 := by
  rw [rotation_sq,← coordinateKilling_scalar_energy hn _ hx]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  rw [lie_part _ hU]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (scalarPart_le (tensorLieDerivative (coordinateKilling i) U x)) 2
  rwa [sq_abs] at hh

end YauGap.Components
