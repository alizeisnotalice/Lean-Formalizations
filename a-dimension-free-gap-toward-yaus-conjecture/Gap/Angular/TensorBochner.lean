module

public import Gap.Angular.TensorColumnEnergy

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

/-- Half of the sum of the squared three-tensor curl coordinates. All
slots are projected onto the genuine tangent space by the covariant derivative. -/
noncomputable def roundTensorHalfCurlSq (W : Amb n → End n) (x : Amb n) : ℝ :=
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let D := fun i j k ↦ ⟪b i, covDTensor W x (b j) (b k)⟫_ℝ
  ∑ k, (1/2 : ℝ) * ∑ i, ∑ j, columnCurl D i j k ^ 2

theorem sum_tensorColumn_curlEnergy (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hTan : TangentRoundTensor W) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (hSym : ∀ u v, ⟪W x u,v⟫_ℝ = ⟪u,W x v⟫_ℝ) :
    (∑ k, Hodge.alternatingNormSquared (covD (fun y ↦ W y (EuclideanSpace.basisFun (Fin (n+2)) ℝ k)) x)) =
      roundTensorHalfCurlSq W x := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  unfold roundTensorHalfCurlSq
  dsimp only
  apply Finset.sum_congr rfl
  intro k _
  unfold Hodge.alternatingNormSquared
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold columnCurl
  change (⟪b i,covD (fun y ↦ W y (b k)) x (b j)⟫_ℝ -
    ⟪b j,covD (fun y ↦ W y (b k)) x (b i)⟫_ℝ)^2 = _
  have hP (u : Amb n) : W x (proj x u) = W x u := by
    simp only [proj_apply,map_sub,map_smul,(hTan x hx).1,smul_zero,sub_zero]
  simp only [tensorColumn_covD hn hW hTan hx,hP,inner_sub_right,real_inner_smul_right]
  rw [← hSym (b i) (b j),real_inner_comm (W x (b i)) (b j)]
  ring

theorem continuous_hsSq : Continuous (hsSq : End n → ℝ) := by
  let T : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
  exact (LinearMap.continuous_of_finiteDimensional T).norm.pow 2

theorem continuous_alternatingNormSquared : Continuous (Hodge.alternatingNormSquared (n := n)) := by
  unfold Hodge.alternatingNormSquared
  refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_)
  exact (((continuous_const.inner (continuous_id.clm_apply continuous_const)).sub
    (continuous_const.inner (continuous_id.clm_apply continuous_const))).pow 2)

theorem continuous_roundTensorCovEnergy {W : Amb n → End n} (hW : ContDiff ℝ ∞ W) :
    Continuous (roundTensorCovEnergy W) := by
  unfold roundTensorCovEnergy
  exact continuous_finsetSum _ fun i _ ↦ continuous_hsSq.comp
    (covDTensor_contDiff hW contDiff_const).continuous

theorem continuous_roundTensorHalfCurlSq {W : Amb n → End n} (hW : ContDiff ℝ ∞ W) :
    Continuous (roundTensorHalfCurlSq W) := by
  unfold roundTensorHalfCurlSq
  dsimp only
  apply continuous_finsetSum
  intro k _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  unfold columnCurl
  exact ((continuous_const.inner ((covDTensor_contDiff hW contDiff_const).continuous.clm_apply continuous_const)).sub
    (continuous_const.inner ((covDTensor_contDiff hW contDiff_const).continuous.clm_apply continuous_const))).pow 2

/-- The tensor curl–div Bochner identity on the actual round probability
volume. Apply the one-form Bochner formula to ambient columns; the normal
column corrections recover the full curvature term for the tensor. -/
theorem round_tensor_curl_div_bochner (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hTan : TangentRoundTensor W)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪W x u,v⟫_ℝ = ⟪u,W x v⟫_ℝ) :
    (∫ x, roundTensorHalfCurlSq W x ∂round n) + (∫ x, ‖divTensor W x‖^2 ∂round n) =
      (∫ x, roundTensorCovEnergy W x ∂round n) +
        (((n : ℝ)+1) / n) * (∫ x, hsSq (W x) ∂round n) -
        (n : ℝ)⁻¹ * ∫ x, (LinearMap.trace ℝ (Amb n) (W x).toLinearMap)^2 ∂round n := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let Y (k : Fin (n+2)) := fun x ↦ W x (b k)
  have hY (k : Fin (n+2)) : ContDiff ℝ ∞ (Y k) := hW.clm_apply contDiff_const
  have hB (k : Fin (n+2)) := round_oneForm_bochner hn (hY k)
    (fun x hx ↦ (hTan x hx).2 (b k))
  have hSum := Finset.sum_congr rfl (fun k (_ : k ∈ (Finset.univ : Finset (Fin (n+2)))) ↦ hB k)
  simp only [Finset.sum_add_distrib] at hSum
  have hVol := isotropic_round_stress hn
  have hi (k : Fin (n+2)) : Integrable (fun x ↦ hsSq (covD (Y k) x)) (round n) :=
    hVol.integrable (continuous_hsSq.comp (contDiff_covD (hY k)).continuous)
  have hj (k : Fin (n+2)) : Integrable (fun x ↦ ‖Y k x‖^2) (round n) :=
    hVol.integrable ((hY k).continuous.norm.pow 2)
  have hk (k : Fin (n+2)) : Integrable (fun x ↦ Hodge.alternatingNormSquared (covD (Y k) x)) (round n) :=
    hVol.integrable (continuous_alternatingNormSquared.comp (contDiff_covD (hY k)).continuous)
  have hl (k : Fin (n+2)) : Integrable (fun x ↦ divS (Y k) x ^2) (round n) :=
    hVol.integrable ((contDiff_divS (hY k)).continuous.pow 2)
  rw [← integral_finsetSum _ (fun k _ ↦ hi k), ← integral_finsetSum _ (fun k _ ↦ hj k),
    ← integral_finsetSum _ (fun k _ ↦ hk k), ← integral_finsetSum _ (fun k _ ↦ hl k)] at hSum
  have hA := integral_congr_ae ((round_support n).mono fun x hx ↦ sum_tensorColumn_covEnergy hn hW hTan hx)
  have hD := integral_congr_ae ((round_support n).mono fun x hx ↦ sum_tensorColumn_divEnergy hn hW hTan hx)
  have hC := integral_congr_ae ((round_support n).mono fun x hx ↦ sum_tensorColumn_curlEnergy hn hW hTan hx (hSym x hx))
  change _ + _ = _ + _ at hSum
  rw [hA,hD,hC] at hSum
  have hBasis (x : Amb n) : ∑ k, ‖Y k x‖^2 = hsSq (W x) := (hsSq_eq_sum_columns (W x)).symm
  simp only [hBasis] at hSum
  let a := (n : ℝ)⁻¹
  have hWi : Integrable (fun x ↦ hsSq (W x)) (round n) :=
    hVol.integrable (continuous_hsSq.comp hW.continuous)
  have hCov : Integrable (roundTensorCovEnergy W) (round n) :=
    hVol.integrable (continuous_roundTensorCovEnergy hW)
  have hDiv : Integrable (fun x ↦ ‖divTensor W x‖^2) (round n) :=
    hVol.integrable ((contDiff_divTensor hW).continuous.norm.pow 2)
  have hTr : Integrable (fun x ↦ (LinearMap.trace ℝ (Amb n) (W x).toLinearMap)^2) (round n) := by
    simp_rw [← Hodge.traceCLM_apply]
    exact hVol.integrable (((Hodge.traceCLM n).continuous.comp hW.continuous).pow 2)
  have hWi' : Integrable (fun x ↦ a * hsSq (W x)) (round n) := hWi.const_mul a
  have hTr' : Integrable (fun x ↦ a * (LinearMap.trace ℝ (Amb n) (W x).toLinearMap)^2) (round n) :=
    hTr.const_mul a
  rw [integral_add hCov hWi',integral_add hDiv hTr',integral_const_mul,integral_const_mul] at hSum
  have hScale : ((n : ℝ)+1) / n = 1 + a := by
    have hnR : (n : ℝ) ≠ 0 := by positivity
    rw [add_div,div_self hnR,one_div]
  rw [hScale,add_mul,one_mul]
  rw [show (n : ℝ)⁻¹ = a from rfl]
  linarith only [hSum]

end YauGap.Geometry
