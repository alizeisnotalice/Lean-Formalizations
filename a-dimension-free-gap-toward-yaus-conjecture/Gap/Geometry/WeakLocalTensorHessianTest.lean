module

public import Gap.Geometry.WeakLocalTensorSmoothSourceTest
public import Gap.Angular.ClippingLpContinuity

/-! # The scalar Hessian test of the true weak corrected tensor -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.RankOne
  YauGap.Recovery YauGap.Moving YauGap.Endpoint
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ g : Amb n → ℝ} {d : Amb n → Amb n} {A : Amb n → End n}

def weakLocalTensorChargeCoeff (hn : 0 < n) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (W : SmoothSymTangentTensorFields n) (x : Amb n) : ℝ :=
  (1/2)*(ρ x*⟪localCurlTestTime hn l W x,roundCurlRankThree (complement A) x⟫_ℝ +
    ⟪gradS ρ x,wedgeTestVector (complement A x) (localCurlTestTime hn l W x)⟫_ℝ) +
      ρ x*curvatureLine A (localCurvatureTestTime hn l W) x

def weakLocalTensorGradientCoeff (hn : 0 < n) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (W : SmoothSymTangentTensorFields n) (x : Amb n) : Amb n :=
  ((1/2)*ρ x) • wedgeTestVector (complement A x) (localCurlTestTime hn l W x) -
    ρ x • (A x).adjoint (localCurrentTestTime hn l W x)

theorem weakLocalTensorCoeffs_continuous (hn : 0 < n) (pair : SmoothPair ρ A)
    {l : ℝ} (hl : 0 ≤ l) (W : SmoothSymTangentTensorFields n) :
    Continuous (weakLocalTensorChargeCoeff hn l ρ A W) ∧ Continuous (weakLocalTensorGradientCoeff hn l ρ A W) := by
  have hW := (smoothSymTangent W).1
  have hC := rankThreeHeatPrimitiveSingle_contDiff hn hl (roundCurlRankThree_contDiff hW)
  have hR := primitive_smooth hn hl (contDiff_divTensor hW)
  have hK := tensorHeatPrimitive_smooth hn hl hW
  have hB : ContDiff ℝ ∞ (complement A) := contDiff_proj.sub pair.2.1
  have hWedge := wedgeTestVector_continuous hB.continuous hC.continuous
  have hι : Continuous (fun x => ⟪localCurlTestTime hn l W x,roundCurlRankThree (complement A) x⟫_ℝ) :=
    hC.continuous.inner (roundCurlRankThree_contDiff hB).continuous
  have hAdj := (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp pair.2.1.continuous
  exact ⟨(((pair.1.continuous.mul hι).add ((contDiff_gradS pair.1).continuous.inner hWedge)).const_mul
    (1/2)).add (pair.1.continuous.mul (curvatureLine_cont pair hK.continuous)),
    ((pair.1.continuous.const_mul (1/2)).smul hWedge).sub
      (pair.1.continuous.smul (hAdj.clm_apply hR.continuous))⟩

set_option maxHeartbeats 1400000 in
theorem localTensorWeakSources_coeffs (hn : 0 < n) (pair : SmoothPair ρ A)
    (hg : VolumeHOne g d) {l : ℝ} (hl : 0 ≤ l) (W : SmoothSymTangentTensorFields n) :
    localTensorWeakSourcesPair hn l ρ g A d W =
      ∫ x, g x*weakLocalTensorChargeCoeff hn l ρ A W x+
        ⟪d x,weakLocalTensorGradientCoeff hn l ρ A W x⟫_ℝ ∂round n := by
  let μ := round n
  let X := localCurlTestTime hn l W
  let R := localCurrentTestTime hn l W
  let K := localCurvatureTestTime hn l W
  let B := complement A
  let G (x : Amb n) := normalTensorSobolevPair ρ g A d X x
  let D (x : Amb n) := ρ x*⟪A x (d x),R x⟫_ℝ
  let E (x : Amb n) := ρ x*(g x*curvatureLine A K x)
  have hW := (smoothSymTangent W).1
  have hC := (rankThreeHeatPrimitiveSingle_contDiff hn hl (roundCurlRankThree_contDiff hW)).continuous
  have hR := (primitive_smooth hn hl (contDiff_divTensor hW)).continuous
  have hK := (tensorHeatPrimitive_smooth hn hl hW).continuous
  have hB : ContDiff ℝ ∞ B := contDiff_proj.sub pair.2.1
  have hWedge := wedgeTestVector_continuous hB.continuous hC
  have hg₁ := hg.1
  have hd₁ := hg.2.1
  have hI (f : Amb n → ℝ) (hf : Continuous f) : Integrable (fun x => g x*f x) μ :=
    memLp_one_iff_integrable.mp (hg₁.mul (memLp_roundSupport (round_support n) hf))
  have hV (f : Amb n → Amb n) (hf : Continuous f) : Integrable (fun x => ⟪d x,f x⟫_ℝ) μ := by
    have h := memLp_roundSupport (round_support n) hf
    apply (L2.integrable_inner (hd₁.toLp d) (h.toLp f)).congr
    filter_upwards [hd₁.coeFn_toLp,h.coeFn_toLp] with x hx hy
    rw [hx,hy]
  let f x := ρ x*⟪X x,roundCurlRankThree B x⟫_ℝ +
    ⟪gradS ρ x,wedgeTestVector (B x) (X x)⟫_ℝ
  let v x := ρ x • wedgeTestVector (B x) (X x)
  let z x := ρ x • (A x).adjoint (R x)
  have hf : Continuous f := (pair.1.continuous.mul (hC.inner (roundCurlRankThree_contDiff hB).continuous)).add
    ((contDiff_gradS pair.1).continuous.inner hWedge)
  have hv : Continuous v := pair.1.continuous.smul hWedge
  have hAdj := (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp pair.2.1.continuous
  have hz : Continuous z := pair.1.continuous.smul (hAdj.clm_apply hR)
  have hGEq (x : Amb n) : G x = g x*f x+⟪d x,v x⟫_ℝ := by
    unfold G normalTensorSobolevPair f v B
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right]
    ring
  have hDEq (x : Amb n) : D x = ⟪d x,z x⟫_ℝ := by
    unfold D z
    rw [real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  have hEEq (x : Amb n) : E x = g x*(ρ x*curvatureLine A K x) := by unfold E; ring
  have hIG : Integrable G μ := by
    rw [funext hGEq]
    exact (hI f hf).add (hV v hv)
  have hID : Integrable D μ := by
    rw [funext hDEq]
    exact hV z hz
  have hIE : Integrable E μ := by
    rw [funext hEEq]
    exact hI _ (pair.1.continuous.mul (curvatureLine_cont pair hK))
  unfold localTensorWeakSourcesPair
  rw [weighted_integral_eq_mul pair,weighted_integral_eq_mul pair]
  change (1/2)*(∫ x,G x ∂μ) - (∫ x,D x ∂μ) + (∫ x,E x ∂μ) = _
  have hIGD : Integrable (fun x => (1/2)*G x-D x) μ := (hIG.const_mul _).sub hID
  rw [← integral_const_mul,← integral_sub (hIG.const_mul _) hID,← integral_add hIGD hIE]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (1/2)*G x-D x+E x = _
    rw [hGEq,hDEq,hEEq]
    change (1/2)*(g x*f x+⟪d x,v x⟫_ℝ)-⟪d x,z x⟫_ℝ+g x*(ρ x*curvatureLine A K x) =
      g x*((1/2)*f x+ρ x*curvatureLine A K x)+
        ⟪d x,((1/2)*ρ x) • wedgeTestVector (B x) (X x)-z x⟫_ℝ
    simp only [v,inner_sub_right,real_inner_smul_right]
    ring

set_option maxHeartbeats 1600000 in
theorem weak_local_tensor_hessian_test (hn : 0 < n) (pair : SmoothPair ρ A)
    (hg : VolumeHOne g d) {l : ℝ} (hl : 0 < l) (W : SmoothSymTangentTensorFields n) :
    localTensorWeakSourcesPair hn l ρ g A d W =
      ∫ x, (ρ x*g x)*localTensorScalarTest hn l A W x ∂round n := by
  let μ := round n
  let e := weakLocalTensorChargeCoeff hn l ρ A W
  let f := weakLocalTensorGradientCoeff hn l ρ A W
  let k (x : Amb n) := ρ x*localTensorScalarTest hn l A W x
  obtain ⟨hc₁,hc₂⟩ := weakLocalTensorCoeffs_continuous hn pair hl.le W
  have hc₃ : Continuous k := pair.1.continuous.mul (localTensorScalarTest_smooth hn pair hl.le W).continuous
  have he := memLp_roundSupport (round_support n) hc₁
  have hf := memLp_roundSupport (round_support n) hc₂
  have hk := memLp_roundSupport (round_support n) hc₃
  obtain ⟨hG,hD,G,hGs,hL,hLD⟩ := hg
  have hG₂ (j : ℕ) : MemLp (G j) 2 μ := memLp_roundSupport (round_support n) (hGs j).continuous
  have hD₂ (j : ℕ) : MemLp (gradS (G j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hGs j)).continuous
  let v := hG.toLp g
  let w := hD.toLp d
  let vj (j : ℕ) := (hG₂ j).toLp (G j)
  let wj (j : ℕ) := (hD₂ j).toLp (gradS (G j))
  have hVlim : Tendsto vj atTop (𝓝 v) := tendsto_toLp_of_norm_sq_difference hG₂ hG
    (by simpa only [Real.norm_eq_abs,sq_abs] using hL)
  have hWlim : Tendsto wj atTop (𝓝 w) :=
    tendsto_toLp_of_norm_sq_difference hD₂ hD hLD
  have hScalar (G : Amb n → ℝ) (hG : MemLp G 2 μ) (F : Amb n → ℝ) (hF : MemLp F 2 μ) :
      ⟪hG.toLp G,hF.toLp F⟫_ℝ = ∫ x, G x*F x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp,hF.coeFn_toLp] with x hx hy
    rw [hx,hy,Real.inner_apply,mul_comm]
  have hVector (D : Amb n → Amb n) (hD : MemLp D 2 μ) :
      ⟪hD.toLp D,hf.toLp f⟫_ℝ = ∫ x,⟪D x,f x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hD.coeFn_toLp,hf.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hI (G : Amb n → ℝ) (hG : MemLp G 2 μ) (D : Amb n → Amb n) (hD : MemLp D 2 μ) :
      (∫ x, G x*e x+⟪D x,f x⟫_ℝ ∂μ) = ⟪hG.toLp G,he.toLp e⟫_ℝ+⟪hD.toLp D,hf.toLp f⟫_ℝ := by
    rw [hScalar,hVector]
    refine integral_add (memLp_one_iff_integrable.mp (hG.mul he)) ?_
    apply (L2.integrable_inner (hD.toLp D) (hf.toLp f)).congr
    filter_upwards [hD.coeFn_toLp,hf.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hEq (j : ℕ) : ⟪vj j,he.toLp e⟫_ℝ+⟪wj j,hf.toLp f⟫_ℝ = ⟪vj j,hk.toLp k⟫_ℝ := by
    change ⟪(hG₂ j).toLp (G j),he.toLp e⟫_ℝ+
      ⟪(hD₂ j).toLp (gradS (G j)),hf.toLp f⟫_ℝ = ⟪(hG₂ j).toLp (G j),hk.toLp k⟫_ℝ
    rw [← hI,hScalar]
    rw [← localTensorWeakSources_coeffs hn pair (volumeHOne_of_smooth (hGs j)) hl.le W,
      local_tensor_weakSources_smooth_eq hn pair (hGs j) zero_lt_one hl W]
    exact integral_congr_ae (ae_of_all _ fun _ => by unfold k; ring)
  have hL₁ : Tendsto (fun j => ⟪vj j,he.toLp e⟫_ℝ) atTop (𝓝 ⟪v,he.toLp e⟫_ℝ) :=
    hVlim.inner tendsto_const_nhds
  have hL₂ : Tendsto (fun j => ⟪wj j,hf.toLp f⟫_ℝ) atTop (𝓝 ⟪w,hf.toLp f⟫_ℝ) :=
    hWlim.inner tendsto_const_nhds
  have hLim₁ := hL₁.add hL₂
  have hLim₂ : Tendsto (fun j => ⟪vj j,hk.toLp k⟫_ℝ) atTop (𝓝 ⟪v,hk.toLp k⟫_ℝ) :=
    hVlim.inner tendsto_const_nhds
  have hLim : ⟪v,he.toLp e⟫_ℝ+⟪w,hf.toLp f⟫_ℝ = ⟪v,hk.toLp k⟫_ℝ :=
    tendsto_nhds_unique (hLim₁.congr' (Eventually.of_forall hEq)) hLim₂
  rw [localTensorWeakSources_coeffs hn pair ⟨hG,hD,G,hGs,hL,hLD⟩ hl.le W]
  rw [show (∫ x,g x*e x+⟪d x,f x⟫_ℝ ∂μ) = _ from hI g hG d hD,hLim,hScalar]
  exact integral_congr_ae (ae_of_all _ fun _ => by unfold k; ring)

end YauGap.Geometry
