module

public import Gap.Angular.IntegratedNormalScore
public import Gap.Geometry.CorrectedDivergence

open MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Real probability-volume Hilbert–Schmidt pairing of tangent tensors. -/
noncomputable def roundTensorPair (n : ℕ) (U V : Amb n → End n) : ℝ :=
  ∫ x, ⟪tensorCoordinates (U x), tensorCoordinates (V x)⟫_ℝ ∂round n

theorem continuous_tensorPair {U V : Amb n → End n} (hU : Continuous U) (hV : Continuous V) :
    Continuous (fun x ↦ ⟪tensorCoordinates (U x), tensorCoordinates (V x)⟫_ℝ) := by
  let L : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional _
  exact (hL.comp hU).inner (hL.comp hV)

theorem roundTensorPair_comm (U V : Amb n → End n) :
    roundTensorPair n U V = roundTensorPair n V U :=
  integral_congr_ae (Filter.Eventually.of_forall (fun _ ↦ real_inner_comm _ _))

theorem roundTensorPair_add_left (hn : 0 < n) {U V W : Amb n → End n}
    (hU : Continuous U) (hV : Continuous V) (hW : Continuous W) :
    roundTensorPair n (U+V) W = roundTensorPair n U W + roundTensorPair n V W := by
  unfold roundTensorPair
  simp only [Pi.add_apply,map_add,inner_add_left]
  exact integral_add ((isotropic_round_stress hn).integrable (continuous_tensorPair hU hW))
    ((isotropic_round_stress hn).integrable (continuous_tensorPair hV hW))

theorem roundTensorPair_add_right (hn : 0 < n) {U V W : Amb n → End n}
    (hU : Continuous U) (hV : Continuous V) (hW : Continuous W) :
    roundTensorPair n U (V+W) = roundTensorPair n U V + roundTensorPair n U W := by
  rw [roundTensorPair_comm U (V+W), roundTensorPair_add_left hn hV hW hU, roundTensorPair_comm V U,
    roundTensorPair_comm W U]

theorem roundTensorPair_hessian (hn : 0 < n) {u v : Amb n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    roundTensorPair n (hessS u) (hessS v) =
      (∫ x, lapS u x * lapS v x ∂round n) - ∫ x, ⟪gradS u x,gradS v x⟫_ℝ ∂round n := by
  have hh := round_mixed_bochner hn hu (contDiff_gradS hv)
    (fun x hx ↦ proj_tangent hn hx (gradient v x))
  exact eq_sub_iff_add_eq.mpr hh

noncomputable def normalChargeTensor (ρ : Amb n → ℝ) (A : Amb n → End n)
    (G : Amb n → ℝ) : Amb n → End n :=
  fun x ↦ (ρ x * G x) • complement A x

theorem continuous_normalChargeTensor {G : Amb n → ℝ} (h : SmoothPair ρ A)
    (hG : Continuous G) : Continuous (normalChargeTensor ρ A G) :=
  (h.1.continuous.mul hG).smul (continuous_complement h.2.1.continuous)

/-- Actual cross integration by parts for the charge tensor against any
round Hessian. No mean-zero hypothesis is used. -/
theorem roundTensorPair_normalCharge_hessian (hn : 0 < n) (h : SmoothPair ρ A)
    {G u : Amb n → ℝ} (hG : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ u) :
    roundTensorPair n (normalChargeTensor ρ A G) (hessS u) =
      (∫ x, ρ x * G x * lapS u x ∂round n) + mixedEnergy (weighted ρ) A u G := by
  rw [mixedEnergy_eq_integral_Lop hn h hu hG, weighted_integral_eq_mul h]
  have hρG := h.1.continuous.mul hG.continuous
  have hL := (isotropic_round_stress hn).integrable (hρG.mul (contDiff_lapS hu).continuous)
  have hiL : Integrable (fun x ↦ ρ x * G x * lapS u x) (round n) := hL
  have hiA : Integrable (fun x ↦ ρ x * (G x * Lop A u x)) (round n) := by
    have hLop : Continuous (Lop A u) := by
      unfold Lop
      simp_rw [← Hodge.traceCLM_apply]
      exact ((Hodge.traceCLM n).continuous.comp (h.2.1.continuous.clm_comp
        (contDiff_covD (contDiff_gradS hu)).continuous)).neg
    exact (isotropic_round_stress hn).integrable (h.1.continuous.mul (hG.continuous.mul hLop))
  rw [← integral_add hiL hiA,roundTensorPair]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  have hA := (h.2.2.2 x hx).2.1
  rw [normalChargeTensor,map_smul,real_inner_smul_left,
    real_inner_comm (tensorCoordinates (hessS u x)) (tensorCoordinates (complement A x)),
    tensor_inner_eq_trace _ _ (complement_symmetric hA), complement, ContinuousLinearMap.sub_comp]
  have hP : (proj x).comp (hessS u x) = hessS u x :=
    ContinuousLinearMap.ext (fun z ↦ proj_idempotent hn hx _)
  rw [hP,ContinuousLinearMap.toLinearMap_sub,map_sub]
  change (ρ x * G x) * (lapS u x + Lop A u x) = _
  ring

end YauGap.Geometry
