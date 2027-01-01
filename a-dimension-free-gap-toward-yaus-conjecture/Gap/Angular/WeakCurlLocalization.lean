module

public import Gap.Angular.WeakWedgePairConvergence
public import Gap.Selection.RankThreeSobolevMultiplier

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

def tensorSmoothCutLp {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
    Lp (TensorCoordinates n) 2 (round n) →L[ℝ] Lp (TensorCoordinates n) 2 (round n) :=
  roundContinuousFiber (fun x ↦ η x • ContinuousLinearMap.id ℝ (TensorCoordinates n))
    (hη.continuous.smul continuous_const)

theorem tensorSmoothCutLp_ae {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η)
    (W : Lp (TensorCoordinates n) 2 (round n)) :
    tensorSmoothCutLp hη W =ᵐ[round n] fun x ↦ η x • W x :=
  roundContinuousFiber_ae _ _ W

theorem tensorSmoothCutLp_eq {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η)
    (W : SmoothSymTangentTensorFields n) :
    tensorSmoothCutLp hη (smoothSymTangentToLp W) = smoothSymTangentToLp (smoothTensorScalarMul hη W) := by
  apply Lp.ext
  filter_upwards [tensorSmoothCutLp_ae hη (smoothSymTangentToLp W),smoothSymTangentToLp_ae W,
    smoothSymTangentToLp_ae (smoothTensorScalarMul hη W)] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  exact (map_smul tensorCoordinates _ _).symm

def tensorSmoothCut {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
    smoothTensorLTwoSpace n →L[ℝ] smoothTensorLTwoSpace n :=
  ((tensorSmoothCutLp hη).comp (smoothTensorLTwoSpace n).subtypeL).codRestrict _ (by
    intro W
    let S : Set (smoothTensorLTwoSpace n) := {V | tensorSmoothCutLp hη V ∈ smoothTensorLTwoSpace n}
    have hC : IsClosed S := (smoothTensorLTwoSpace_closed n).preimage
      ((tensorSmoothCutLp hη).continuous.comp (smoothTensorLTwoSpace n).subtypeL.continuous)
    have hR : Set.range (smoothTensorLTwo n) ⊆ S := by
      rintro _ ⟨V,rfl⟩
      change tensorSmoothCutLp hη (smoothSymTangentToLp V) ∈ smoothTensorLTwoSpace n
      rw [tensorSmoothCutLp_eq]
      exact (smoothTensorLTwo n (smoothTensorScalarMul hη V)).property
    exact closure_minimal hR hC (smoothTensorLTwo_dense n W))

theorem tensorSmoothCut_eq {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) (W : SmoothSymTangentTensorFields n) :
    tensorSmoothCut hη (smoothTensorLTwo n W) = smoothTensorLTwo n (smoothTensorScalarMul hη W) :=
  Subtype.ext (tensorSmoothCutLp_eq hη W)

/-- Multiplication of an arbitrary completed physical tensor by a
smooth cutoff has the expected distributional curl product rule. -/
theorem curlAgainstSmooth_cutoff (hn : 0 < n) {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η)
    {F : Amb n → RankThree n} (hF : ContDiff ℝ ∞ F) (W : smoothTensorLTwoSpace n) :
    curlAgainstSmooth hn hF (tensorSmoothCut hη W) =
      curlAgainstSmooth hn (hη.smul hF) W +
        ∫ x, ⟪(W : Lp (TensorCoordinates n) 2 (round n)) x,wedgeSecondTest (gradS η x) (F x)⟫_ℝ ∂round n := by
  let μ := round n
  let R x := wedgeSecondTest (gradS η x) (F x)
  have hRlp : MemLp R 2 μ := wedgeSecondTest_memLp
    (memLp_roundSupport (round_support n) (contDiff_gradS hη).continuous) hF.continuous
  let V := hRlp.toLp R
  let f := (curlAgainstSmooth hn hF).comp (tensorSmoothCut hη)
  let g := curlAgainstSmooth hn (hη.smul hF)
  let k := (innerSL ℝ V).comp (smoothTensorLTwoSpace n).subtypeL
  let S : Set (smoothTensorLTwoSpace n) := {W | f W=g W+k W}
  have hc : IsClosed S := isClosed_eq f.continuous (g.continuous.add k.continuous)
  have hPair (W : smoothTensorLTwoSpace n) :
      k W = ∫ x,⟪(W : Lp (TensorCoordinates n) 2 μ) x,R x⟫_ℝ ∂μ := by
    change ⟪V,(W : Lp (TensorCoordinates n) 2 μ)⟫_ℝ = _
    rw [real_inner_comm (W : Lp (TensorCoordinates n) 2 μ) V,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hRlp.coeFn_toLp] with x hx
    change ⟪(W : Lp (TensorCoordinates n) 2 μ) x,V x⟫_ℝ = _
    rw [show V x=R x from hx]
  have hin : Set.range (smoothTensorLTwo n) ⊆ S := by
    rintro _ ⟨W,rfl⟩
    change curlAgainstSmooth hn hF (tensorSmoothCut hη (smoothTensorLTwo n W)) =
      curlAgainstSmooth hn (hη.smul hF) (smoothTensorLTwo n W)+k (smoothTensorLTwo n W)
    rw [tensorSmoothCut_eq,curlAgainstSmooth_eq,curlAgainstSmooth_eq,hPair]
    let d x := ⟪η x • F x,roundCurlRankThree W.val x⟫_ℝ
    let e x := ⟪smoothSymTangentToLp W x,R x⟫_ℝ
    have hDi : Integrable d μ :=
      (isotropic_round_stress hn).integrable ((hη.continuous.smul hF.continuous).inner
        (roundCurlRankThree_contDiff (smoothSymTangent W).1).continuous)
    have hEi : Integrable e μ := by
      refine (L2.integrable_inner (𝕜 := ℝ) (smoothSymTangentToLp W) V).congr ?_
      filter_upwards [hRlp.coeFn_toLp] with x hx
      change ⟪smoothSymTangentToLp W x,V x⟫_ℝ = _
      rw [show V x=R x from hx]
    change (∫ x,⟪F x,roundCurlRankThree (smoothTensorScalarMul hη W).val x⟫_ℝ ∂μ) = (∫ x,d x ∂μ)+(∫ x,e x ∂μ)
    rw [← integral_add hDi hEi]
    apply integral_congr_ae
    filter_upwards [smoothSymTangentToLp_ae W,round_support n] with x hx hr
    unfold d e R
    rw [roundCurlRankThree_smooth_product hn hη W hr,inner_add_right,real_inner_smul_right,
      real_inner_smul_left,hx,wedgeSecondTest_pair]
  have hEq : W ∈ S := closure_minimal hin hc (smoothTensorLTwo_dense n W)
  exact (show f W=g W+k W from hEq).trans (by rw [hPair])

end YauGap.Geometry
