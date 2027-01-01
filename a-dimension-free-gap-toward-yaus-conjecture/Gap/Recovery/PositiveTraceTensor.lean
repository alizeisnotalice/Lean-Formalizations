module

public import Gap.Recovery.PositiveTraceVector
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Geometry Heat Selection InnerProductSpace
open scoped InnerProductSpace ContDiff Topology

variable {n : ℕ}

theorem round_opNorm_sq_le_sum_basis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Amb n →L[ℝ] V) :
    ‖T‖ ^ 2 ≤ ∑ i, ‖T (coordinateVector i)‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let S := ∑ i, ‖T (b i)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hOp : ‖T‖ ≤ Real.sqrt S := by
    apply T.opNorm_le_bound (Real.sqrt_nonneg _)
    intro x
    let u : Fin (n+2) → ℝ := fun i => ⟪b i,x⟫_ℝ
    let v : Fin (n+2) → ℝ := fun i => ‖T (b i)‖
    have hSum : ‖T x‖ ≤ ∑ i, |u i| * v i := by
      have hX := congrArg T (b.sum_repr' x)
      change T (∑ i, u i • b i) = T x at hX
      rw [map_sum] at hX
      simp_rw [map_smul] at hX
      rw [← hX]
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_sum_le (s := Finset.univ) (fun i => u i • T (b i))
    have hDist : (∑ i, |u i| ^ 2) = ‖x‖ ^ 2 := by
      simpa only [Real.norm_eq_abs] using b.sum_sq_norm_inner_right x
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n+2)))
      (fun i => |u i|) v
    change (∑ i, |u i| * v i) ^ 2 ≤ (∑ i, |u i| ^ 2) * S at hCS
    rw [hDist] at hCS
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hS, mul_comm]
    exact ((sq_le_sq₀ (norm_nonneg _)
      (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))).mpr hSum).trans hCS
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hOp).trans_eq (Real.sq_sqrt hS)

/-- Covariant derivative of a tangent endomorphism in Hilbert
coordinates. The base direction and both tensor slots are projected. -/
def roundTensorCovD (Y : Amb n → End n) (x : Amb n) : Amb n →L[ℝ] TensorCoordinates n :=
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  J.comp ((C (proj x)).comp ((C.flip (proj x)).comp ((fderiv ℝ Y x).comp (proj x))))

theorem continuous_roundTensorCovD {Y : Amb n → End n} (hY : ContDiff ℝ ∞ Y) :
    Continuous (roundTensorCovD Y) := by
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  have hP : Continuous (proj (n := n)) := continuous_proj
  have hL : Continuous (fun x => C (proj x)) := C.continuous.comp hP
  have hR : Continuous (fun x => C.flip (proj x)) := C.flip.continuous.comp hP
  have hDY : Continuous (fderiv ℝ Y) := (hY.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuous
  exact (continuous_const (y := J)).clm_comp
    (hL.clm_comp (hR.clm_comp (hDY.clm_comp hP)))

theorem roundTensorCovD_metric {Y : Amb n → End n} (hY : IsRoundSymmetricTensor Y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (v : Amb n) :
    ⟪tensorCoordinates (Y x), fderiv ℝ (fun y => tensorCoordinates (Y y)) x (proj x v)⟫_ℝ =
      ⟪tensorCoordinates (Y x), roundTensorCovD Y x v⟫_ℝ := by
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let P := proj x
  let L := fderiv ℝ Y x (P v)
  have ht : P.comp (Y x) = Y x := by
    ext1 a
    exact proj_eq_self_of_tangent (hY.tangent x hx a)
  have hr : (Y x).comp P = Y x := comp_proj_of_annihilates (hY.radial x hx)
  have hD := J.hasFDerivAt.comp x (hY.smooth.differentiable (by simp) x).hasFDerivAt
  have hd := hD.fderiv
  change fderiv ℝ (fun y => tensorCoordinates (Y y)) x = _ at hd
  rw [hd]
  change ⟪tensorCoordinates (Y x), tensorCoordinates L⟫_ℝ =
    ⟪tensorCoordinates (Y x), tensorCoordinates (P.comp (L.comp P))⟫_ℝ
  rw [real_inner_comm (tensorCoordinates L) (tensorCoordinates (Y x)),
    real_inner_comm (tensorCoordinates (P.comp (L.comp P))) (tensorCoordinates (Y x)),
    tensor_inner_eq_trace _ _ (hY.symmetric x hx), tensor_inner_eq_trace _ _ (hY.symmetric x hx)]
  rw [← ContinuousLinearMap.comp_assoc (Y x) P (L.comp P), hr,
    ← ContinuousLinearMap.comp_assoc (Y x) L P]
  calc
    _ = LinearMap.trace ℝ (Amb n) ((P.comp (Y x)).comp L).toLinearMap := by rw [ht]
    _ = LinearMap.trace ℝ (Amb n) (((Y x).comp L).comp P).toLinearMap := by
      rw [ContinuousLinearMap.comp_assoc]
      simp only [ContinuousLinearMap.toLinearMap_comp]
      exact LinearMap.trace_comp_comm' _ _

/-- The actual positive trace inequality for a smooth tangent symmetric
tensor with its full Hilbert covariant derivative. -/
theorem actual_round_positive_trace_symmetricTensor (hn : 0 < n)
    (f : Lp ℝ 2 (round n)) {Y : Amb n → End n} (hY : IsRoundSymmetricTensor Y)
    {M l B : ℝ} (hM : 0 ≤ M) (hl : 0 < l) (hB : 0 ≤ B)
    (hF : ∀ᵐ y ∂round n, 0 ≤ f y ∧ f y ≤ M)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t f x) ≤ B) :
    (∫ x, f x * hsSq (Y x) ∂round n) ≤ B / (1 - Real.exp (-1)) *
      ∫ x, l⁻¹ * hsSq (Y x) + ∑ i, ‖roundTensorCovD Y x (coordinateVector i)‖ ^ 2 ∂round n := by
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let V := fun x => J (Y x)
  let C := roundTensorCovD Y
  have hV : ContDiff ℝ ∞ V := J.contDiff.comp hY.smooth
  have hC : Continuous C := continuous_roundTensorCovD hY.smooth
  have hMain := actual_round_positive_trace_length hn f hV C hC
    (fun _ hx => roundTensorCovD_metric hY hx) hM hl hB hF hFirst
  apply hMain.trans
  have hExp : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hB hExp)
  have hMass := (hV.continuous.norm.pow 2).const_mul l⁻¹
  apply integral_mono
  · exact round_integrable_of_continuous (hMass.add (hC.norm.pow 2))
  · exact round_integrable_of_continuous
      (hMass.add (continuous_finsetSum _ fun i _ =>
        (hC.clm_apply (continuous_const (y := coordinateVector i))).norm.pow 2))
  · exact fun x => add_le_add_right (round_opNorm_sq_le_sum_basis (C x)) _

end YauGap.Recovery
