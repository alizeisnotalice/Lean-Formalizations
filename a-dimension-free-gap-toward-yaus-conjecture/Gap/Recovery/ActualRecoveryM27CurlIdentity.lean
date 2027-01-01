module

public import Gap.Recovery.ActualRecoveryM25UniformAssembly
public import Gap.Angular.WeakSampledCurlIdentity
public import Gap.Geometry.CommonWeakCurlLoad
public import Gap.Selection.PotentialCappedLimit

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 1600000 in
/-- The exact M:27 localized charge has a genuine weak derivative, and
the distributional curl uses the original corrected Hessian, the
derivative of the actual outer cutoff, and the round curvature term. -/
theorem actual_recovery_M27_localized_curl_identity (hn : 0<n)
    (pair : SmoothPair ρ A) (s : ℝ)
    (f b : Amb n→ℝ) (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (η : Amb n→ℝ) (dη : Amb n→Amb n) (hη : VolumeHOne η dη)
    (hBox : ∀ᵐ x ∂round n,η x ∈ Icc (0:ℝ) 1) :
    let g x := η x*b x
    let dg x := b x • dη x+η x • gradS b x
    let Z := correctedTensor ρ A s f b
    let Pi := normalChargeTensor ρ A b
    let C x := (-(n:ℝ)⁻¹) • Geometry.wedgeRankThree (gradS f x) (proj x)
    ∃ hG : VolumeHOne g dg, ∃ P : smoothTensorLTwoSpace n,
      (P : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n]
        (fun x => η x • Geometry.tensorCoordinates (Z x)) ∧
      ∀ Y : Amb n→RankThree n, ∀ hY : ContDiff ℝ ∞ Y,
        Integrable (fun x=>⟪Y x,Geometry.wedgeRankThree (dη x) (Z x)⟫_ℝ) (round n) ∧
        Integrable (fun x=>⟪Y x,Geometry.wedgeRankThree (dη x) (Pi x)⟫_ℝ) (round n) ∧
        Integrable (fun x=>s*η x*⟪Y x,C x⟫_ℝ) (round n) ∧
        curlAgainstSmooth hn hY (weakNormalChargeTensor hn pair hG) =
          curlAgainstSmooth hn hY P -
          (∫ x,⟪Y x,Geometry.wedgeRankThree (dη x) (Z x)⟫_ℝ -
            ⟪Y x,Geometry.wedgeRankThree (dη x) (Pi x)⟫_ℝ +
            s*η x*⟪Y x,C x⟫_ℝ ∂round n) := by
  intro g dg Z Pi C
  let q := ρ*b
  let y := smoothGraphMap n ⟨f,hf⟩
  let W := η*q
  let dW x := q x • dη x+η x • gradS q x
  let T := smoothComplementTensor hn pair
  have hq : ContDiff ℝ ∞ q := pair.1.mul hb
  have hqH := volumeHOne_of_smooth hq
  have hW := volumeHOne_mul_smooth hη hq
  have hG : VolumeHOne g dg := volumeHOne_mul_smooth hη hb
  have hBound : ∀ᵐ x ∂round n,|η x|≤(1:ℝ) := hBox.mono fun x hx => by
    rw [abs_of_nonneg hx.1]; exact hx.2
  have hGrad : ∀ᵐ x ∂round n,dW x-η x • gradS q x=q x • dη x :=
    Eventually.of_forall fun _ => add_sub_cancel_right _ _
  obtain ⟨ZL,N,P,hZ,hN,hP,hCurl⟩ := weak_corrected_curl_identity_data hn T s y hqH hW hη
    (by norm_num : (0:ℝ)≤1) hBound (Eventually.of_forall fun _=>rfl) hGrad
  have hHr : roundH2Hess y =ᵐ[round n] hessS f := roundH2Hess_smooth_ae hf
  have hGr : roundH2Gradient y =ᵐ[round n] gradS f :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous).coeFn_toLp
  have hZe : (fun x => s • roundH2Hess y x+q x • T.val x) =ᵐ[round n] Z :=
    hHr.mono fun x hx => by
      change s • roundH2Hess y x+q x • T.val x=Z x
      rw [hx]; rfl
  have hCe : (fun x => (-(n:ℝ)⁻¹) • Geometry.wedgeRankThree (roundH2Gradient y x) (proj x)) =ᵐ[round n] C :=
    hGr.mono fun x hx => by
      change (-(n:ℝ)⁻¹) • Geometry.wedgeRankThree (roundH2Gradient y x) (proj x)=C x
      rw [hx]
  have hNe : (N : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n]
      (fun x=>Geometry.tensorCoordinates (normalChargeTensor ρ A g x)) := by
    filter_upwards [hN] with x hx
    rw [hx]
    change (η x*(ρ x*b x)) • Geometry.tensorCoordinates (complement A x) =
      Geometry.tensorCoordinates ((ρ x*(η x*b x)) • complement A x)
    rw [map_smul]
    congr 1
    ring
  have hN_eq : N = weakNormalChargeTensor hn pair hG := by
    apply Subtype.ext
    exact Lp.ext (hNe.trans (weakNormalChargeTensor_ae hn pair hG).symm)
  have hPi (x : Amb n) : Geometry.wedgeRankThree (dW x-η x • gradS q x) (T.val x) =
      Geometry.wedgeRankThree (dη x) (Pi x) := by
    rw [show dW x-η x • gradS q x=q x • dη x from add_sub_cancel_right _ _]
    apply PiLp.ext
    rintro ⟨i,j,k⟩
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    change wedgeTensor ((ρ x*b x) • dη x) (complement A x) (e i) (e j) (e k) =
      wedgeTensor (dη x) ((ρ x*b x) • complement A x) (e i) (e j) (e k)
    rw [wedgeTensor_smul]
    simp only [wedgeTensor,real_inner_smul_left]
    ring
  refine ⟨hG,P,hP.trans (hZe.mono fun x hx => congrArg (fun z => η x • Geometry.tensorCoordinates z) hx),?_⟩
  intro Y hY
  obtain ⟨hA,hB,hC,hEq⟩ := hCurl Y hY
  have hA' : Integrable (fun x=>⟪Y x,Geometry.wedgeRankThree (dη x) (Z x)⟫_ℝ) (round n) :=
    hA.congr (hZe.mono fun x hx => congrArg (fun z=>⟪Y x,Geometry.wedgeRankThree (dη x) z⟫_ℝ) hx)
  have hB' : Integrable (fun x=>⟪Y x,Geometry.wedgeRankThree (dη x) (Pi x)⟫_ℝ) (round n) :=
    hB.congr (Eventually.of_forall fun x => congrArg (fun z=>⟪Y x,z⟫_ℝ) (hPi x))
  have hC' : Integrable (fun x=>s*η x*⟪Y x,C x⟫_ℝ) (round n) :=
    hC.congr (hCe.mono fun x hx => congrArg (fun z=>s*η x*⟪Y x,z⟫_ℝ) hx)
  refine ⟨hA',hB',hC',?_⟩
  rw [← hN_eq,hEq]
  congr 1
  apply integral_congr_ae
  filter_upwards [hZe,hCe] with x hz hc
  change ⟪Y x,Geometry.wedgeRankThree (dη x) (s • roundH2Hess y x+q x • T.val x)⟫_ℝ-
   ⟪Y x,Geometry.wedgeRankThree (dW x-η x • gradS q x) (T.val x)⟫_ℝ+
   s*η x*⟪Y x,(-(n:ℝ)⁻¹) • Geometry.wedgeRankThree (roundH2Gradient y x) (proj x)⟫_ℝ = _
  change s • roundH2Hess y x+q x • T.val x=Z x at hz
  change (-(n:ℝ)⁻¹) • Geometry.wedgeRankThree (roundH2Gradient y x) (proj x)=C x at hc
  rw [hz,hPi,hc]

end YauGap.Recovery
