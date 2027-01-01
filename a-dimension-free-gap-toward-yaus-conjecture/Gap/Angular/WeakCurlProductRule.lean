module

public import Gap.Angular.WeakCorrectedCurlInput
public import Gap.Angular.WeakSobolevTangency
public import Gap.Angular.LocalWedgePairing

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

def wedgeTensorFirstLinear (T : End n) : Amb n →ₗ[ℝ] RankThree n where
  toFun d := wedgeRankThree d T
  map_add' u v := by
    ext ⟨i,j,k⟩
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    change wedgeTensor (u+v) T (e i) (e j) (e k) =
      wedgeTensor u T (e i) (e j) (e k)+wedgeTensor v T (e i) (e j) (e k)
    simp only [wedgeTensor,inner_add_left]
    ring
  map_smul' r u := by
    ext ⟨i,j,k⟩
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    change wedgeTensor (r • u) T (e i) (e j) (e k) = r*wedgeTensor u T (e i) (e j) (e k)
    simp only [wedgeTensor,real_inner_smul_left]
    ring

def wedgeTestVector (T : End n) (F : RankThree n) : Amb n :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ∑ i, ⟪F,wedgeRankThree (e i) T⟫_ℝ • e i

theorem wedgeTestVector_pair (T : End n) (F : RankThree n) (d : Amb n) :
    ⟪d,wedgeTestVector T F⟫_ℝ = ⟪F,wedgeRankThree d T⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let L := wedgeTensorFirstLinear T
  have h := congrArg L (e.sum_repr' d)
  change L (∑ i,⟪e i,d⟫_ℝ • e i) = L d at h
  rw [map_sum] at h
  simp_rw [map_smul] at h
  change ⟪d, ∑ i,⟪F,L (e i)⟫_ℝ • e i⟫_ℝ = ⟪F,L d⟫_ℝ
  rw [← h,inner_sum,inner_sum]
  simp only [real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (e i) d,mul_comm]

theorem wedgeTestVector_continuous {T : Amb n → End n} {F : Amb n → RankThree n}
    (hT : Continuous T) (hF : Continuous F) : Continuous (fun x ↦ wedgeTestVector (T x) (F x)) := by
  unfold wedgeTestVector
  refine continuous_finsetSum _ fun i _ ↦ ?_
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hW : Continuous (fun x ↦ wedgeRankThree (e i) (T x)) :=
    continuous_wedgeRankThree.comp ((continuous_const (y := e i)).prodMk hT)
  exact (hF.inner (𝕜 := ℝ) hW).smul (continuous_const (y := e i))

theorem roundCurlRankThree_smooth_product (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (T : SmoothSymTangentTensorFields n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) :
    roundCurlRankThree (smoothTensorScalarMul hf T).val x =
      f x • roundCurlRankThree T.val x+wedgeRankThree (gradS f x) (T.val x) := by
  ext ⟨i,j,k⟩
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hW : rankThreePair (wedgeRankThree (gradS f x) (T.val x)) (e i) (e j) (e k) =
      wedgeTensor (gradS f x) (T.val x) (e i) (e j) (e k) := by rw [rankThreePair_e]; rfl
  rw [← rankThreePair_e,← rankThreePair_e,rankThreePair_add,rankThreePair_smul,hW]
  simp only [roundCurlRankThree_pair]
  exact roundTensorCurl_product_rule hn hf (smoothSymTangent T).1 hx ((smoothSymTangent T).2.1 x hx) _ _ _

/-- Physical curl of a product with a weak Sobolev scalar, represented
both in the input volume L² space and by its actual weak derivative. -/
theorem weak_round_curl_sobolev_product (hn : 0 < n) (T : SmoothSymTangentTensorFields n)
    {f : Amb n → ℝ} {df : Amb n → Amb n} (h : VolumeHOne f df) :
    ∃ W : smoothTensorLTwoSpace n,
      (W : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n]
        (fun x ↦ f x • tensorCoordinates (T.val x)) ∧
      ∀ F : Amb n → RankThree n, ∀ hF : ContDiff ℝ ∞ F,
        curlAgainstSmooth hn hF W =
          ∫ x, f x*⟪F x,roundCurlRankThree T.val x⟫_ℝ+
            ⟪df x,wedgeTestVector (T.val x) (F x)⟫_ℝ ∂round n := by
  let μ := round n
  obtain ⟨hf,hdf,φ,hφ,hM,hGrad⟩ := h
  have hΦ (j : ℕ) : MemLp (φ j) 2 μ := memLp_roundSupport (round_support n) (hφ j).continuous
  have hG (j : ℕ) : MemLp (gradS (φ j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hφ j)).continuous
  let T₀ x := ContinuousLinearMap.toSpanSingleton ℝ (tensorCoordinates (T.val x))
  have hT₀ : Continuous T₀ :=
    (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := TensorCoordinates n)).continuous.comp
      (tensorCoordinates.toContinuousLinearMap.continuous.comp (smoothSymTangent T).1.continuous)
  let B := roundContinuousFiber T₀ hT₀
  let U := hf.toLp f
  let Uj j := (hΦ j).toLp (φ j)
  have hU : Tendsto Uj atTop (𝓝 U) := tendsto_toLp_of_norm_sq_difference hΦ hf
    (by simpa only [Real.norm_eq_abs,sq_abs] using hM)
  let Wj j := smoothTensorScalarMul (hφ j) T
  have hWj (j : ℕ) : B (Uj j) = smoothSymTangentToLp (Wj j) := by
    apply Lp.ext
    filter_upwards [roundContinuousFiber_ae T₀ hT₀ (Uj j),(hΦ j).coeFn_toLp,
      smoothSymTangentToLp_ae (Wj j)] with x hx hy hz
    change B (Uj j) x = smoothSymTangentToLp (Wj j) x
    rw [hx,show Uj j x=φ j x from hy,hz]
    exact (map_smul tensorCoordinates _ _).symm
  have hCon : Tendsto (fun j ↦ smoothSymTangentToLp (Wj j)) atTop (𝓝 (B U)) :=
    (B.continuous.continuousAt.tendsto.comp hU).congr fun j ↦ hWj j
  have hIn := (smoothTensorLTwoSpace_closed n).mem_of_tendsto hCon
    (Eventually.of_forall fun j ↦ (smoothTensorLTwo n (Wj j)).property)
  let W : smoothTensorLTwoSpace n := ⟨B U,hIn⟩
  have hW : (W : Lp (TensorCoordinates n) 2 μ) =ᵐ[μ] fun x ↦ f x • tensorCoordinates (T.val x) := by
    filter_upwards [roundContinuousFiber_ae T₀ hT₀ U,hf.coeFn_toLp] with x hx hy
    change B U x = _
    rw [hx,show U x=f x from hy]
    rfl
  refine ⟨W,hW,?_⟩
  intro F hF
  let g x := ⟪F x,roundCurlRankThree T.val x⟫_ℝ
  let G x := wedgeTestVector (T.val x) (F x)
  have hg : Continuous g := hF.continuous.inner (roundCurlRankThree_contDiff (smoothSymTangent T).1).continuous
  have hG₀ : Continuous G := wedgeTestVector_continuous (smoothSymTangent T).1.continuous hF.continuous
  let gL := (memLp_roundSupport (round_support n) hg).toLp g
  let gVectorLp := (memLp_roundSupport (round_support n) hG₀).toLp G
  let dUj j := (hG j).toLp (gradS (φ j))
  let dU := hdf.toLp df
  have hdU : Tendsto dUj atTop (𝓝 dU) :=
    tendsto_toLp_of_norm_sq_difference hG hdf hGrad
  have hFirst : Tendsto (fun j ↦ ⟪Uj j,gL⟫_ℝ+⟪dUj j,gVectorLp⟫_ℝ) atTop
      (𝓝 (⟪U,gL⟫_ℝ+⟪dU,gVectorLp⟫_ℝ)) :=
    (hU.inner (𝕜 := ℝ) tendsto_const_nhds).add (hdU.inner (𝕜 := ℝ) tendsto_const_nhds)
  have hCon' : Tendsto (fun j ↦ smoothTensorLTwo n (Wj j)) atTop (𝓝 W) := by
    apply tendsto_subtype_rng.mpr
    exact hCon
  have hSecond := (curlAgainstSmooth hn hF).continuous.continuousAt.tendsto.comp hCon'
  have hRep {v : Amb n → ℝ} {dv : Amb n → Amb n} {V : Lp ℝ 2 μ} {dV : Lp (Amb n) 2 μ}
      (hV : V =ᵐ[μ] v) (hdV : dV =ᵐ[μ] dv)
      (hVL : Integrable (fun x ↦ v x*g x) μ) (hdVL : Integrable (fun x ↦ ⟪dv x,G x⟫_ℝ) μ) :
      ⟪V,gL⟫_ℝ+⟪dV,gVectorLp⟫_ℝ = ∫ x,v x*g x+⟪dv x,G x⟫_ℝ ∂μ := by
    rw [L2.inner_def,L2.inner_def,integral_add hVL hdVL]
    congr 1
    · apply integral_congr_ae
      filter_upwards [hV,(memLp_roundSupport (round_support n) hg).coeFn_toLp] with x hx hy
      rw [hx,show gL x=g x from hy,Real.inner_apply,mul_comm]
    · apply integral_congr_ae
      filter_upwards [hdV,(memLp_roundSupport (round_support n) hG₀).coeFn_toLp] with x hx hy
      rw [hx,show gVectorLp x=G x from hy]
  have hAg : MemLp g 2 μ := memLp_roundSupport (round_support n) hg
  have hAG : MemLp G 2 μ := memLp_roundSupport (round_support n) hG₀
  have hInt (v : Amb n → Amb n) (hv : MemLp v 2 μ) :
      Integrable (fun x ↦ ⟪v x,G x⟫_ℝ) μ := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hv.toLp v) gVectorLp).congr
    filter_upwards [hv.coeFn_toLp,hAG.coeFn_toLp] with x hx hy
    rw [hx,show gVectorLp x=G x from hy]
  have hId (j : ℕ) : ⟪Uj j,gL⟫_ℝ+⟪dUj j,gVectorLp⟫_ℝ = curlAgainstSmooth hn hF (smoothTensorLTwo n (Wj j)) := by
    rw [hRep (hΦ j).coeFn_toLp (hG j).coeFn_toLp ((hΦ j).integrable_mul hAg) (hInt _ (hG j)),
      curlAgainstSmooth_eq]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [roundCurlRankThree_smooth_product hn (hφ j) T hx,inner_add_right,real_inner_smul_right]
    rw [wedgeTestVector_pair]
  have hEq := tendsto_nhds_unique (hFirst.congr hId) hSecond
  rw [← hEq,hRep hf.coeFn_toLp hdf.coeFn_toLp (hf.integrable_mul hAg) (hInt _ hdf)]

end YauGap.Geometry
