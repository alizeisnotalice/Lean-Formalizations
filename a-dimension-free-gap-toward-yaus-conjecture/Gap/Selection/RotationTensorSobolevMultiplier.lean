module

public import Gap.Selection.RotationTensorScaledJetSpace
public import Gap.Selection.DenseJetOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

local notation "tc" => Geometry.tensorCoordinates

def tensorSmoothMul {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    SmoothTensorFields n →ₗ[ℝ] SmoothTensorFields n where
  toFun U := ⟨fun x => χ x • U.val x,hχ.smul (smoothTensor U)⟩
  map_add' U V := Subtype.ext (funext fun x => smul_add (χ x) (U.val x) (V.val x))
  map_smul' a V := Subtype.ext (funext fun x => smul_comm (χ x) a (V.val x))

theorem tensorJet_scalar_mul {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    rotationTensorJet (fun y => χ y • V y) x =
      χ x • rotationTensorJet V x+rotationTensorWeightJet χ (V x) x := by
  ext p : 1
  let K := coordinateKilling p
  let c := Real.sqrt (1/(2*(n : ℝ)))
  change c • tc (tensorLieDerivative K (fun y => χ y • V y) x) =
    χ x • (c • tc (tensorLieDerivative K V x))+(c*fderiv ℝ χ x (K x)) • tc (V x)
  rw [tensorLieDerivative_scalar_mul K hχ hV,map_add,map_smul,map_smul,smul_add,smul_comm c (χ x),smul_smul,add_comm]

theorem tensorScaledJet_scalar_mul {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (t : ℝ) (x : Amb n) :
    tensorScaledFullJet t (fun y => χ y • V y) x =
      χ x • tensorScaledFullJet t V x + WithLp.toLp 2 (0,rotationTensorWeightJet χ (V x) x) := by
  unfold tensorScaledFullJet tensorScaledCutJet
  rw [tensorJet_scalar_mul hχ hV]
  apply (WithLp.equiv 2 _).injective
  change ((Real.sqrt t⁻¹ * 1) • tc (χ x • V x),(1 : ℝ) •
      (χ x • rotationTensorJet V x+rotationTensorWeightJet χ (V x) x)) =
    (χ x • ((Real.sqrt t⁻¹ * 1) • tc (V x))+0,χ x • ((1 : ℝ) • rotationTensorJet V x)+rotationTensorWeightJet χ (V x) x)
  rw [map_smul,smul_comm (Real.sqrt t⁻¹ * 1) (χ x)]
  simp only [one_smul,add_zero]

theorem tensorScaledJet_value_le {t : ℝ} (ht : 0 < t) (V : Amb n → End n) (x : Amb n) :
    ‖tc (V x)‖ ≤ Real.sqrt t * ‖tensorScaledFullJet t V x‖ := by
  have h : ‖tensorScaledFullJet t V x‖^2 =
      ‖rotationTensorJet V x‖^2+t⁻¹*‖tc (V x)‖^2 := by
    unfold tensorScaledFullJet
    rw [tensorScaledCutJet_normSq ht.le,one_pow,one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [mul_pow,Real.sq_sqrt ht.le,h]
  calc
    _ = t * (t⁻¹ * ‖tc (V x)‖^2) := by rw [← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
    _ ≤ t * (‖rotationTensorJet V x‖^2+t⁻¹*‖tc (V x)‖^2) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) ht.le

theorem tensorSmoothMul_jet_bound (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {G : ℝ} (hG : 0 ≤ G)
    (hχ₀ : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1)
    (hχ₁ : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS χ x‖ ≤ G) (V : SmoothTensorFields n) :
    ‖tensorSobolevJet n t (tensorSmoothMul hχ V)‖ ≤
      (1+G*Real.sqrt t)*‖tensorSobolevJet n t V‖ := by
  let D := 1+G*Real.sqrt t
  have hD : 0 ≤ D := by unfold D; positivity
  have hv (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖tensorScaledFullJet t (tensorSmoothMul hχ V).val x‖ ≤ D*‖tensorScaledFullJet t V.val x‖ := by
    change ‖tensorScaledFullJet t (fun y => χ y • V.val y) x‖ ≤ _
    rw [tensorScaledJet_scalar_mul hχ (smoothTensor V)]
    dsimp only [D]
    refine (norm_add_le _ _).trans ?_
    have he : ‖WithLp.toLp 2 ((0 : TensorCoordinates n),rotationTensorWeightJet χ (V.val x) x)‖ =
        ‖rotationTensorWeightJet χ (V.val x) x‖ := by
      rw [WithLp.prod_norm_eq_of_L2]
      change Real.sqrt (‖(0 : TensorCoordinates n)‖^2+‖rotationTensorWeightJet χ (V.val x) x‖^2) = _
      rw [norm_zero,zero_pow two_ne_zero,zero_add,Real.sqrt_sq (norm_nonneg _)]
    rw [he,norm_smul,Real.norm_eq_abs,rotationTensorWeightJet_norm hn χ (V.val x) hx,add_mul,one_mul]
    apply add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hχ₀ x hx))
    exact ((mul_le_mul_of_nonneg_right (hχ₁ x hx) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (tensorScaledJet_value_le ht V.val x) hG)).trans_eq (by ring)
  let W := tensorSmoothMul hχ V
  change ‖tensorScaledFullJetLp t W‖ ≤ D*‖tensorScaledFullJetLp t V‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).1
  rw [mul_pow,hilbert_Lp_normSq,hilbert_Lp_normSq,← integral_const_mul]
  have hIW := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (tensorScaledFullJetLp t W))).1
    (Lp.memLp (tensorScaledFullJetLp t W))
  have hIV := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (tensorScaledFullJetLp t V))).1
    (Lp.memLp (tensorScaledFullJetLp t V))
  apply integral_mono_ae hIW (hIV.const_mul _)
  filter_upwards [tensorScaledFullJetLp_ae t W,tensorScaledFullJetLp_ae t V,round_support n]
    with x hW hV hx
  change ‖tensorScaledFullJetLp t W x‖^2 ≤ D^2*‖tensorScaledFullJetLp t V x‖^2
  rw [hW,hV,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hv x hx) 2

set_option maxHeartbeats 1800000 in
theorem tensorSmoothMul_extension (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1) :
    ∃ P : tensorSobolevSpace n t →L[ℝ] tensorSobolevSpace n t, ∀ V,
      P (tensorSobolevJet n t V) = tensorSobolevJet n t (tensorSmoothMul hχ V) := by
  let S : Set (Amb n) := sphere 0 (Real.sqrt n)
  have hCompact : IsCompact S := isCompact_sphere 0 _
  have hC : ContinuousOn (gradS χ) S := (contDiff_gradS hχ).continuous.continuousOn
  obtain ⟨G,hG⟩ := hCompact.exists_bound_of_continuousOn hC
  let B := max 0 G
  have hB : 0 ≤ B := le_max_left _ _
  have hGB (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖gradS χ x‖ ≤ B := by
    have hXS : x ∈ S := mem_sphere_zero_iff_norm.mpr hx
    exact (hG x hXS).trans (le_max_right _ _)
  let J : SmoothTensorFields n →ₗ[ℝ] tensorSobolevSpace n t := tensorSobolevJet n t
  let M : SmoothTensorFields n →ₗ[ℝ] tensorSobolevSpace n t := J.comp (tensorSmoothMul hχ)
  have hBD : ∀ v, ‖M v‖ ≤ (1+B*Real.sqrt t)*‖J v‖ :=
    tensorSmoothMul_jet_bound hn ht hχ hB hχ₀ hGB
  let K : ℝ := 1+B*Real.sqrt t
  have hK : 0 ≤ K := add_nonneg zero_le_one (mul_nonneg hB (Real.sqrt_nonneg _))
  have hExt := @dense_jet_operator_extension (↥(SmoothTensorFields n)) (↥(tensorSobolevSpace n t))
    (inferInstanceAs (AddCommGroup (SmoothTensorFields n)))
    (inferInstanceAs (Module ℝ (SmoothTensorFields n)))
    (inferInstanceAs (NormedAddCommGroup (tensorSobolevSpace n t)))
    (inferInstanceAs (InnerProductSpace ℝ (tensorSobolevSpace n t)))
    (tensorSobolevSpace_complete n t)
  have hJD : DenseRange J := tensorSobolevJet_dense n t
  obtain ⟨P,_,hP⟩ := hExt J hJD M hK hBD
  exact ⟨P,hP⟩

end YauGap.Selection
