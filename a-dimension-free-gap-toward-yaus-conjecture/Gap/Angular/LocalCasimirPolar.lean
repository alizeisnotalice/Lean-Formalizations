module

public import Gap.Angular.LocalCasimirPair

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

/-- The actual contraction on antisymmetric three-tensor components. -/
noncomputable def halfCurlPair (V W : Amb n → End n) (x : Amb n) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ∑ k, (1/2 : ℝ)*∑ i, ∑ j, roundTensorCurl V x (e i) (e j) (e k) *
    roundTensorCurl W x (e i) (e j) (e k)

noncomputable def curvatureTensorPair (V W : Amb n → End n) (x : Amb n) : ℝ :=
  (((n : ℝ)+1)*⟪tensorCoordinates (V x),tensorCoordinates (W x)⟫_ℝ -
    roundTensorTrace V x*roundTensorTrace W x)/n

theorem halfCurlPair_diag (V : Amb n → End n) (x : Amb n) :
    halfCurlPair V V x = roundTensorHalfCurlSq V x := by
  unfold halfCurlPair roundTensorHalfCurlSq
  dsimp only
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold columnCurl roundTensorCurl
  ring

theorem continuous_halfCurlPair {V W : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    Continuous (halfCurlPair V W) := by
  have hC {T : Amb n → End n} (hT : ContDiff ℝ ∞ T) (u v w : Amb n) :
      Continuous (fun x ↦ roundTensorCurl T x u v w) :=
    (continuous_const.inner ((covDTensor_contDiff hT contDiff_const).continuous.clm_apply continuous_const)).sub
      (continuous_const.inner ((covDTensor_contDiff hT contDiff_const).continuous.clm_apply continuous_const))
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (hC hV _ _ _).mul (hC hW _ _ _))

theorem continuous_curvatureTensorPair {V W : Amb n → End n} (hV : Continuous V) (hW : Continuous W) :
    Continuous (curvatureTensorPair V W) := by
  have hc {U : Amb n → End n} (hU : Continuous U) : Continuous (roundTensorTrace U) := by
    unfold roundTensorTrace
    simp_rw [← Hodge.traceCLM_apply]
    exact (Hodge.traceCLM n).continuous.comp hU
  exact (((continuous_tensorPair hV hW).const_mul _).sub ((hc hV).mul (hc hW))).div_const _

theorem halfCurlSq_add_expand {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    roundTensorHalfCurlSq (V+W) x =
      roundTensorHalfCurlSq V x+roundTensorHalfCurlSq W x+2*halfCurlPair V W x := by
  simp only [← halfCurlPair_diag,halfCurlPair,roundTensorCurl_add hV hW,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem curvatureTensorEnergy_add_expand (V W : Amb n → End n) (x : Amb n) :
    tensorCurvatureEnergy (V+W) x =
      tensorCurvatureEnergy V x+tensorCurvatureEnergy W x+2*curvatureTensorPair V W x := by
  unfold tensorCurvatureEnergy curvatureTensorPair roundTensorTrace hsSq
  simp only [Pi.add_apply,map_add,norm_add_sq_real,
    ContinuousLinearMap.toLinearMap_add]
  ring

theorem divTensor_add_field {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    divTensor (V+W) x = divTensor V x+divTensor W x := by
  change divTensor (fun y ↦ V y+W y) x = _
  simpa only [one_smul] using divTensor_add_smul hV hW 1 1 x

/-- Polarization on the same round probability volume gives the exact
bilinear positive rotation generator. -/
theorem round_tensor_casimir_bilinear (hn : 0 < n) {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hTV : TangentRoundTensor V) (hTW : TangentRoundTensor W)
    (hSV : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    (hSW : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ) :
    -roundTensorPair n V (tensorCasimirField W) =
      (∫ x, halfCurlPair V W x ∂round n) +
      (∫ x, ⟪divTensor V x,divTensor W x⟫_ℝ ∂round n) +
      ∫ x, curvatureTensorPair V W x ∂round n := by
  have hTadd : TangentRoundTensor (V+W) := by
    intro x hx
    constructor
    · change V x x+W x x = _
      rw [(hTV x hx).1,(hTW x hx).1,zero_add]
    · intro v
      change ⟪V x v+W x v,x⟫_ℝ = _
      rw [inner_add_left,(hTV x hx).2,(hTW x hx).2,zero_add]
  have hSadd (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (u v : Amb n) :
      ⟪u,(V+W) x v⟫_ℝ = ⟪v,(V+W) x u⟫_ℝ := by
    change ⟪u,V x v+W x v⟫_ℝ = ⟪v,V x u+W x u⟫_ℝ
    simp only [inner_add_right,hSV x hx u v,hSW x hx u v]
  have hQ := round_tensor_casimir_exact_energy hn (hV.add hW) hTadd hSadd
  have hQV := round_tensor_casimir_exact_energy hn hV hTV hSV
  have hQW := round_tensor_casimir_exact_energy hn hW hTW hSW
  have hCV := (tensorCasimirField_contDiff hV).continuous
  have hCW := (tensorCasimirField_contDiff hW).continuous
  have hPair := round_tensor_casimir_pair_selfAdjoint hn hV hW
  have hCross := (roundTensorPair_comm W (tensorCasimirField V)).trans hPair
  change -roundTensorPair n (V+W) (tensorCasimirField (V+W)) =
    (∫ x, roundTensorHalfCurlSq (V+W) x ∂round n)+(∫ x, ‖divTensor (V+W) x‖^2 ∂round n)+
      ∫ x, tensorCurvatureEnergy (V+W) x ∂round n at hQ
  rw [tensorCasimirField_add V W hV hW,
    roundTensorPair_add_right hn (U := V+W) (hV.add hW).continuous hCV hCW,
    roundTensorPair_add_left hn hV.continuous hW.continuous hCV,
    roundTensorPair_add_left hn hV.continuous hW.continuous hCW,hCross] at hQ
  let R := round n
  let hVol := isotropic_round_stress hn
  have hIntCurl {T : Amb n → End n} (hT : ContDiff ℝ ∞ T) :
      Integrable (roundTensorHalfCurlSq T) R := hVol.integrable (continuous_roundTensorHalfCurlSq hT)
  have hIntDiv {T : Amb n → End n} (hT : ContDiff ℝ ∞ T) :
      Integrable (fun x ↦ ‖divTensor T x‖^2) R := hVol.integrable ((contDiff_divTensor hT).continuous.norm.pow 2)
  have hIntCurv {T : Amb n → End n} (hT : ContDiff ℝ ∞ T) :
      Integrable (tensorCurvatureEnergy T) R := hVol.integrable (continuous_tensorCurvatureEnergy hT.continuous)
  have hC : Integrable (fun x ↦ 2 * halfCurlPair V W x) R :=
    hVol.integrable ((continuous_halfCurlPair hV hW).const_mul 2)
  have hD : Integrable (fun x ↦ 2 * ⟪divTensor V x,divTensor W x⟫_ℝ) R :=
    hVol.integrable (((contDiff_divTensor hV).continuous.inner (contDiff_divTensor hW).continuous).const_mul 2)
  have hA : Integrable (fun x ↦ 2 * curvatureTensorPair V W x) R :=
    hVol.integrable ((continuous_curvatureTensorPair hV.continuous hW.continuous).const_mul 2)
  simp_rw [halfCurlSq_add_expand hV hW,divTensor_add_field hV hW,norm_add_sq_real,
    curvatureTensorEnergy_add_expand] at hQ
  have hTriple {f g k : Amb n → ℝ} (hf : Integrable f R) (hg : Integrable g R)
      (hk : Integrable k R) : (∫ x, f x+g x+k x ∂R) =
        (∫ x,f x ∂R)+(∫ x,g x ∂R)+(∫ x,k x ∂R) := by
    change (∫ x,(f+g) x+k x ∂R) = _
    rw [integral_add (hf.add hg) hk]
    change (∫ x,f x+g x ∂R)+(∫ x,k x ∂R) = _
    rw [integral_add hf hg]
  rw [hTriple (hIntCurl hV) (hIntCurl hW) hC,
    hTriple (hIntDiv hV) hD (hIntDiv hW),
    hTriple (hIntCurv hV) (hIntCurv hW) hA,
    integral_const_mul,integral_const_mul,integral_const_mul] at hQ
  linarith only [hQ,hQV,hQW]

end YauGap.Geometry
