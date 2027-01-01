module

public import Gap.Angular.PhysicalCurlApproxHelpers

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

/-- The corrected Hessian and its true curl both have strong smooth
approximations. The input Hessian and load are genuine weak jets. -/
theorem corrected_curl_graph_approx (hn : 0 < n) (T : SmoothSymTangentTensorFields n)
    (s : ℝ) (y : RoundDomain n)
    {f : Amb n → ℝ} {df : Amb n → Amb n} (h : VolumeHOne f df) :
    ∃ (W : smoothTensorLTwoSpace n) (c : Lp (RankThree n) 2 (round n))
      (Wj : ℕ → SmoothSymTangentTensorFields n),
      (W : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n]
        (fun x ↦ tensorCoordinates (s • roundH2Hess y x+f x • T.val x)) ∧
      c =ᵐ[round n] (fun x ↦
        s • ((-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x))+
          f x • roundCurlRankThree T.val x+wedgeRankThree (df x) (T.val x)) ∧
      Tendsto (fun j ↦ smoothSymTangentToLp (Wj j)) atTop (𝓝 (W : Lp (TensorCoordinates n) 2 (round n))) ∧
      Tendsto (fun j ↦ smoothTensorCurlToLp (Wj j)) atTop (𝓝 c) := by
  let μ := round n
  obtain ⟨hf,hdf,φ,hφ,hFm,hFg⟩ := h
  have hLp (j : ℕ) : MemLp (φ j) 2 μ := memLp_roundSupport (round_support n) (hφ j).continuous
  have hG (j : ℕ) : MemLp (gradS (φ j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hφ j)).continuous
  let U := hf.toLp f
  let DV := hdf.toLp df
  let Uj j := (hLp j).toLp (φ j)
  let DVj j := (hG j).toLp (gradS (φ j))
  have hU : Tendsto Uj atTop (𝓝 U) :=
    tendsto_toLp_of_norm_sq_difference hLp hf (by simpa only [Real.norm_eq_abs,sq_abs] using hFm)
  have hDV : Tendsto DVj atTop (𝓝 DV) := tendsto_toLp_of_norm_sq_difference hG hdf hFg
  obtain ⟨ys,hys,hY⟩ := mem_closure_iff_seq_limit.mp (smoothRoundH2_denseRange (round_support n) y)
  choose ψ hψ using hys
  let yj j := smoothRoundH2 μ (round_support n) (ψ j).val (Limit.SmoothSphereTests.smooth (ψ j))
  have hYj : Tendsto yj atTop (𝓝 y) := hY.congr (fun j ↦ (hψ j).symm)
  let Wj j := s • smoothHessTensor hn (Limit.SmoothSphereTests.smooth (ψ j))+
    smoothTensorScalarMul (hφ j) T
  let V := s • roundHessTensorLp y+roundScalarTensorLp T U
  let C := s • roundHessianCurlLp y+roundProductCurlLp T U DV
  have hWL (j : ℕ) : smoothSymTangentToLp (Wj j) =
      s • roundHessTensorLp (yj j)+roundScalarTensorLp T (Uj j) := by
    have hH : roundH2Hess (yj j) =ᵐ[μ] hessS (ψ j).val := roundH2Hess_smooth_ae _
    apply Lp.ext
    filter_upwards [smoothSymTangentToLp_ae (Wj j),Lp.coeFn_smul s (roundHessTensorLp (yj j)),
      Lp.coeFn_add (s • roundHessTensorLp (yj j)) (roundScalarTensorLp T (Uj j)),
      roundHessTensorLp_ae (yj j),hH,roundScalarTensorLp_ae T (Uj j),(hLp j).coeFn_toLp]
      with x hW hS hA hL hH hT hU
    rw [hW,hA,Pi.add_apply,hS,Pi.smul_apply,hL,hH,hT,show Uj j x=φ j x from hU]
    change tensorCoordinates (s • hessS (ψ j).val x + φ j x • T.val x) = _
    simp only [map_add,map_smul]
  have hVL : Tendsto (fun j ↦ smoothSymTangentToLp (Wj j)) atTop (𝓝 V) := by
    have hY₀ := (roundHessTensorLp.continuous.continuousAt.tendsto.comp hYj).const_smul s
    have hU₀ := (roundScalarTensorLp T).continuous.continuousAt.tendsto.comp hU
    exact (hY₀.add hU₀).congr (fun j ↦ (hWL j).symm)
  have hVmem := (smoothTensorLTwoSpace_closed n).mem_of_tendsto hVL
    (Eventually.of_forall fun j ↦ (smoothTensorLTwo n (Wj j)).property)
  have hV : V =ᵐ[μ] fun x ↦ tensorCoordinates (s • roundH2Hess y x+f x • T.val x) := by
    filter_upwards [Lp.coeFn_smul s (roundHessTensorLp y),
      Lp.coeFn_add (s • roundHessTensorLp y) (roundScalarTensorLp T U),
      roundHessTensorLp_ae y,roundScalarTensorLp_ae T U,hf.coeFn_toLp]
      with x hS hA hY hT hU
    change V x = _
    rw [show V x = _ from hA,Pi.add_apply,hS,Pi.smul_apply,hY,hT,show U x=f x from hU,map_add,map_smul,map_smul]
  have hC : C =ᵐ[μ] fun x ↦
      s • ((-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x))+
        f x • roundCurlRankThree T.val x+wedgeRankThree (df x) (T.val x) := by
    filter_upwards [Lp.coeFn_smul s (roundHessianCurlLp y),
      Lp.coeFn_add (s • roundHessianCurlLp y) (roundProductCurlLp T U DV),
      roundHessianCurlLp_ae y,roundProductCurlLp_ae T U DV,hf.coeFn_toLp,hdf.coeFn_toLp]
      with x hS hA hY hT hU hD
    change C x = _
    rw [show C x = _ from hA,Pi.add_apply,hS,Pi.smul_apply,hY,hT,show U x=f x from hU,show DV x=df x from hD]
    abel
  refine ⟨⟨V,hVmem⟩,C,Wj,hV,hC,hVL,?_⟩
  have hCP : Tendsto (fun j ↦ roundProductCurlLp T (Uj j) (DVj j)) atTop (𝓝 (roundProductCurlLp T U DV)) := by
    let A := roundContinuousFiber (roundScalarCurlColumn T) (roundScalarCurlColumn_continuous T)
    let G := roundContinuousFiber (fun x ↦ wedgeFirstCLM (T.val x))
      (wedgeFirstCLM_continuous.comp (smoothSymTangent T).1.continuous)
    exact (A.continuous.continuousAt.tendsto.comp hU).add (G.continuous.continuousAt.tendsto.comp hDV)
  have hCL := ((roundHessianCurlLp_continuous.continuousAt.tendsto.comp hYj).const_smul s).add hCP
  refine hCL.congr (fun j ↦ ?_)
  change s • roundHessianCurlLp (yj j)+roundProductCurlLp T (Uj j) (DVj j) = smoothTensorCurlToLp (Wj j)
  rw [roundHessianCurlLp_smooth_eq hn (Limit.SmoothSphereTests.smooth (ψ j)),roundProductCurlLp_smooth_eq hn T (hφ j)]
  change _ = smoothTensorCurlToLp (s • smoothHessTensor hn (Limit.SmoothSphereTests.smooth (ψ j))+
    smoothTensorScalarMul (hφ j) T)
  rw [smoothTensorCurlToLp_add,smoothTensorCurlToLp_smul]

end YauGap.Geometry
