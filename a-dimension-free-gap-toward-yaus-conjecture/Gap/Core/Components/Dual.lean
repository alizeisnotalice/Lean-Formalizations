module
public import Gap.Core.Components.Jet

/-! # Scalar dual tests as a contraction of the tensor dual -/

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

def DualBound (r : ℝ) (F : Amb n → ℝ) (N : ℝ) : Prop :=
  ∀ Y : Amb n → ℝ, ContDiff ℝ ∞ Y →
    |∫ x, F x*Y x ∂round n| ≤ N*Real.sqrt (scalarFirstEnergy r Y)

theorem tensor_energy (r : ℝ) (hU : ContDiff ℝ ∞ U) :
    tensorRoundH1 r U = Real.sqrt
      (∫ x, r⁻¹ * hsSq (U x) + ‖rotationTensorJet U x‖^2 ∂round n) := by
  have hc : Continuous (fun x => hsSq (U x)) :=
    ((Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp hU.continuous).norm.pow 2)
  have hi : Integrable (fun x => ‖rotationTensorJet U x‖^2) (round n) :=
    round_integrable_of_continuous ((rotationTensorJet_continuous hU).norm.pow 2)
  rw [integral_add ((round_integrable_of_continuous hc).const_mul r⁻¹) hi,
    integral_const_mul,add_comm]
  rfl

theorem contraction (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (hU : ContDiff ℝ ∞ U) :
    Real.sqrt (scalarFirstEnergy r (scalarPart n ∘ U)) ≤ tensorRoundH1 r U := by
  have hv := (scalarPart n).contDiff.comp hU
  have hc : Continuous (fun x => hsSq (U x)) :=
    ((Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp hU.continuous).norm.pow 2)
  rw [tensor_energy _ hU]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae (round_integrable_of_continuous
    (((hv.continuous.pow 2).const_mul _).add ((contDiff_gradS hv).continuous.norm.pow 2)))
    (round_integrable_of_continuous
      ((hc.const_mul _).add ((rotationTensorJet_continuous hU).norm.pow 2)))
  filter_upwards [round_support n] with x hx
  have ha := pow_le_pow_left₀ (abs_nonneg _) (scalarPart_le (U x)) 2
  rw [sq_abs] at ha
  exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ r⁻¹))
    (part_jet hn hU hx)

theorem DualBound.to_tensor (hn : 0 < n) {r N : ℝ} (hr : 0 ≤ r) (hN : 0 ≤ N)
    (h : DualBound r F N) : TensorDualBound r (lift F) N := by
  intro U hU
  have he : roundTensorPair n (lift F) U = ∫ x,F x*(scalarPart n ∘ U) x ∂round n := by
    unfold roundTensorPair lift
    simp_rw [map_smul,real_inner_smul_left]
    rfl
  rw [he]
  exact (h _ ((scalarPart n).contDiff.comp hU)).trans
    (mul_le_mul_of_nonneg_left (contraction hn hr hU) hN)

theorem isometry (hn : 0 < n) (r : ℝ) (hf : ContDiff ℝ ∞ f) :
    tensorRoundH1 r (lift f) = Real.sqrt (scalarFirstEnergy r f) := by
  rw [tensor_energy _ (lift_smooth hf)]
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [lift_jet hn hf hx]
  exact congrArg (fun z => r⁻¹*z + ‖gradS f x‖^2) (id_sq (n := n) (f x))

end YauGap.Components
