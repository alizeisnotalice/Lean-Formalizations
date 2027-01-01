module

public import Gap.Angular.PhysicalCurlApprox
public import Gap.Angular.ActualSampledWedge

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

/-- The distributional form of (W14). It uses the corrected weak H²
Hessian, the literal smooth normal coefficient, and the actual weak
first jets of the scalar factors. -/
theorem weak_corrected_curl_identity_data (hn : 0 < n) (T : SmoothSymTangentTensorFields n)
    (s : ℝ) (y : RoundDomain n)
    {q W ξ : Amb n → ℝ} {dq dW dξ : Amb n → Amb n}
    (hq : VolumeHOne q dq) (hW : VolumeHOne W dW) (hξ : VolumeHOne ξ dξ)
    {B : ℝ} (hB : 0 ≤ B) (hξB : ∀ᵐ x ∂round n, |ξ x| ≤ B)
    (hVal : ∀ᵐ x ∂round n, W x=ξ x*q x)
    (hGrad : ∀ᵐ x ∂round n, dW x-ξ x • dq x=q x • dξ x) :
    let Z x := s • roundH2Hess y x+q x • T.val x
    let C x := (-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x)
    ∃ (ZL P K : smoothTensorLTwoSpace n),
      (ZL : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ tensorCoordinates (Z x)) ∧
      (P : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ W x • tensorCoordinates (T.val x)) ∧
      (K : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ ξ x • tensorCoordinates (Z x)) ∧
      ∀ F : Amb n → RankThree n, ∀ hF : ContDiff ℝ ∞ F,
        Integrable (fun x ↦ ⟪F x,wedgeRankThree (dξ x) (Z x)⟫_ℝ) (round n) ∧
        Integrable (fun x ↦ ⟪F x,wedgeRankThree (dW x-ξ x • dq x) (T.val x)⟫_ℝ) (round n) ∧
        Integrable (fun x ↦ s*ξ x*⟪F x,C x⟫_ℝ) (round n) ∧
        curlAgainstSmooth hn hF P = curlAgainstSmooth hn hF K -
          (∫ x, ⟪F x,wedgeRankThree (dξ x) (Z x)⟫_ℝ -
            ⟪F x,wedgeRankThree (dW x-ξ x • dq x) (T.val x)⟫_ℝ +
            s*ξ x*⟪F x,C x⟫_ℝ ∂round n) := by
  let μ := round n
  let Z x := s • roundH2Hess y x+q x • T.val x
  let C x := (-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x)
  obtain ⟨V,D,Vj,hZ,hD,hVj,hDj⟩ := corrected_curl_graph_approx hn T s y hq
  obtain ⟨P,hP,hPC⟩ := weak_round_curl_sobolev_product hn T hW
  obtain ⟨K,hK,hKC⟩ := weak_round_curl_product_closed hn V hZ D Vj hVj hDj hξ hB hξB
  refine ⟨V,P,K,hZ,hP,hK,?_⟩
  intro F hF
  let H x := ⟪F x,roundCurlRankThree T.val x⟫_ℝ
  let J x := W x*H x+⟪dW x,wedgeTestVector (T.val x) (F x)⟫_ℝ
  let L x := ξ x*⟪F x,D x⟫_ℝ+⟪F x,wedgeRankThree (dξ x) (Z x)⟫_ℝ
  have hHJ : Continuous H :=
    hF.continuous.inner (roundCurlRankThree_contDiff (smoothSymTangent T).1).continuous
  have hHg : Continuous (fun x ↦ wedgeTestVector (T.val x) (F x)) :=
    wedgeTestVector_continuous (smoothSymTangent T).1.continuous hF.continuous
  have hJL : Integrable J μ := by
    have h₁ : Integrable (fun x ↦ W x*H x) μ :=
      hW.1.integrable_mul (memLp_roundSupport (round_support n) hHJ)
    let w := hW.2.1.toLp dW
    let g := (memLp_roundSupport (round_support n) hHg).toLp (fun x ↦ wedgeTestVector (T.val x) (F x))
    have h₂ : Integrable (fun x ↦ ⟪dW x,wedgeTestVector (T.val x) (F x)⟫_ℝ) μ := by
      refine (L2.integrable_inner (𝕜 := ℝ) w g).congr ?_
      filter_upwards [hW.2.1.coeFn_toLp,(memLp_roundSupport (round_support n) hHg).coeFn_toLp] with x hw hg
      rw [hw,show g x = _ from hg]
    exact h₁.add h₂
  have hFF : MemLp F 2 μ := memLp_roundSupport (round_support n) hF.continuous
  have hRf := memLp_round_bdd_smul hξ.1.aestronglyMeasurable hFF hξB
  let R := hRf.toLp (fun x ↦ ξ x • F x)
  have hDQ := memLp_round_bdd_smul hξ.1.aestronglyMeasurable hq.2.1 hξB
  have hFst : Integrable (fun x ↦ ⟪F x,wedgeRankThree (dξ x) (Z x)⟫_ℝ) μ := by
    let G x := wedgeSecondTest (dξ x) (F x)
    have hG := wedgeSecondTest_memLp hξ.2.1 hF.continuous
    let g := hG.toLp G
    refine (L2.integrable_inner (𝕜 := ℝ) (V : Lp (TensorCoordinates n) 2 μ) g).congr ?_
    filter_upwards [hZ,hG.coeFn_toLp] with x hx hy
    rw [hx,show g x=G x from hy,wedgeSecondTest_pair]
  have hSnd : Integrable (fun x ↦ ⟪F x,wedgeRankThree (dW x-ξ x • dq x) (T.val x)⟫_ℝ) μ := by
    have hu := hW.2.1.sub hDQ
    have hv := memLp_roundSupport (round_support n) hHg
    let a := hu.toLp (fun x ↦ dW x-ξ x • dq x)
    let b := hv.toLp (fun x ↦ wedgeTestVector (T.val x) (F x))
    refine (L2.integrable_inner (𝕜 := ℝ) a b).congr ?_
    filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
    change ⟪a x,b x⟫_ℝ = _
    rw [show a x = _ from hx,show b x = _ from hy,wedgeTestVector_pair]
    rfl
  have hThd : Integrable (fun x ↦ s*ξ x*⟪F x,C x⟫_ℝ) μ := by
    refine ((L2.integrable_inner (𝕜 := ℝ) R (roundHessianCurlLp y)).const_mul s).congr ?_
    filter_upwards [hRf.coeFn_toLp,roundHessianCurlLp_ae y] with x hx hy
    change s*⟪R x,roundHessianCurlLp y x⟫_ℝ = _
    rw [hx,hy,real_inner_smul_left]
    dsimp only [C]
    ring
  have hLL : Integrable L μ := by
    have h₁ : Integrable (fun x ↦ ξ x*⟪F x,D x⟫_ℝ) μ := by
      refine (L2.integrable_inner (𝕜 := ℝ) R D).congr ?_
      filter_upwards [hRf.coeFn_toLp] with x hx
      rw [hx,real_inner_smul_left]
    exact h₁.add hFst
  refine ⟨hFst,hSnd,hThd,?_⟩
  have hDiff : (fun x ↦ L x-J x) =ᵐ[μ] fun x ↦
        ⟪F x,wedgeRankThree (dξ x) (Z x)⟫_ℝ -
          ⟪F x,wedgeRankThree (dW x-ξ x • dq x) (T.val x)⟫_ℝ +
          s*ξ x*⟪F x,C x⟫_ℝ := by
    filter_upwards [hD,hVal,hGrad] with x hx hv hg
    change L x-J x = _
    unfold L J H
    rw [hx,wedgeTestVector_pair,hv]
    simp only [inner_add_right,real_inner_smul_right]
    let R := wedgeTensorFirstLinear (T.val x)
    have hMap : R (dW x-ξ x • dq x) = R (dW x)-ξ x • R (dq x) := by rw [map_sub,map_smul]
    have he : ⟪F x,wedgeRankThree (dW x-ξ x • dq x) (T.val x)⟫_ℝ =
         ⟪F x,wedgeRankThree (dW x) (T.val x)⟫_ℝ-ξ x*⟪F x,wedgeRankThree (dq x) (T.val x)⟫_ℝ := by
      change ⟪F x,R (dW x-ξ x • dq x)⟫_ℝ = _
      rw [hMap,inner_sub_right,real_inner_smul_right]
      rfl
    rw [he]
    simp only [C,real_inner_smul_right]
    ring
  rw [hPC F hF,hKC F hF,← integral_congr_ae hDiff,integral_sub hLL hJL]
  change (∫ x,J x ∂μ) = (∫ x,L x ∂μ)-((∫ x,L x ∂μ)-(∫ x,J x ∂μ))
  ring

/-- The distributional form of (W14). It uses the corrected weak H²
Hessian, the literal smooth normal coefficient, and the actual weak
first jets of the scalar factors. -/
theorem weak_corrected_curl_identity (hn : 0 < n) (T : SmoothSymTangentTensorFields n)
    (s : ℝ) (y : RoundDomain n)
    {q W ξ : Amb n → ℝ} {dq dW dξ : Amb n → Amb n}
    (hq : VolumeHOne q dq) (hW : VolumeHOne W dW) (hξ : VolumeHOne ξ dξ)
    {B : ℝ} (hB : 0 ≤ B) (hξB : ∀ᵐ x ∂round n, |ξ x| ≤ B)
    (hVal : ∀ᵐ x ∂round n, W x=ξ x*q x)
    (hGrad : ∀ᵐ x ∂round n, dW x-ξ x • dq x=q x • dξ x) :
    let Z x := s • roundH2Hess y x+q x • T.val x
    let C x := (-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x)
    ∃ (P K : smoothTensorLTwoSpace n),
      (P : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ W x • tensorCoordinates (T.val x)) ∧
      (K : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ ξ x • tensorCoordinates (Z x)) ∧
      ∀ F : Amb n → RankThree n, ∀ hF : ContDiff ℝ ∞ F,
        curlAgainstSmooth hn hF P = curlAgainstSmooth hn hF K -
          (∫ x, ⟪F x,wedgeRankThree (dξ x) (Z x)⟫_ℝ -
            ⟪F x,wedgeRankThree (dW x-ξ x • dq x) (T.val x)⟫_ℝ +
            s*ξ x*⟪F x,C x⟫_ℝ ∂round n) := by
  obtain ⟨ZL,P,K,hZL,hP,hK,hRest⟩ := weak_corrected_curl_identity_data hn T s y hq hW hξ hB hξB hVal hGrad
  exact ⟨P,K,hP,hK,fun F hF ↦ (hRest F hF).2.2.2⟩

end YauGap.Geometry
