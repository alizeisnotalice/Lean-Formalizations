module

public import Gap.Endpoint.PhaseNormalizedMultiplier
public import Gap.Endpoint.WeakCorrectedTensor
public import Gap.Angular.WeakSampledCurlIdentity
public import Gap.Geometry.CommonWeakCurlLoad

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

/-- The exact distributional normal-curl split for the leading
(P:26) source. A reciprocal multiplier of the ambient amplitude
keeps the corrected Hessian and curvature separate from the one
differentiated multiplier term tested by the common short-time trace. -/
theorem phase_leading_curl_split {n : ℕ} (hn : 0 < n)
    {ρ f m ξ : Amb n → ℝ} {A : Amb n → End n} {dm dξ : Amb n → Amb n}
    (h : SmoothPair ρ A) {s B : ℝ} (hB : 0 ≤ B) (y : RoundDomain n)
    (hf : ContDiff ℝ ∞ f) (hm : VolumeHOne m dm) (hξ : VolumeHOne ξ dξ)
    (hb : ∀ᵐ x ∂round n, |ξ x| ≤ B)
    (hCharge : ∀ᵐ x ∂round n, s*roundH2D n y x = ρ x*f x)
    (hVal : ∀ᵐ x ∂round n, m x=f x*ξ x)
    (hGrad : ∀ᵐ x ∂round n, dm x-ξ x • gradS f x=f x • dξ x) :
    let Z x := s • roundH2Hess y x + (ρ x*f x) • complement A x
    let H x := (-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x)
    ∃ ZL L : smoothTensorLTwoSpace n,
      (ZL : Lp (TensorCoordinates n) 2 (round n)) = roundGraphCorrectedTensor A h.2.1.continuous s y ∧
      (L : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n]
        (fun x => ξ x • roundGraphCorrectedTensor A h.2.1.continuous s y x) ∧
      ∀ Y : SmoothRankThreeFields n,
        Integrable (fun x => ⟪Y.val x,wedgeRankThree (dξ x) (Z x)⟫_ℝ) (round n) ∧
        Integrable (fun x => ρ x*⟪Y.val x,wedgeRankThree (f x • dξ x) (complement A x)⟫_ℝ) (round n) ∧
        Integrable (fun x => s*ξ x*⟪Y.val x,H x⟫_ℝ) (round n) ∧
        (∫ x,normalTensorSobolevPair ρ m A dm Y.val x ∂round n) =
          curlAgainstSmooth hn (smoothRankThree Y) L -
          ∫ x, ⟪Y.val x,wedgeRankThree (dξ x) (Z x)⟫_ℝ -
            ρ x*⟪Y.val x,wedgeRankThree (f x • dξ x) (complement A x)⟫_ℝ +
              s*ξ x*⟪Y.val x,H x⟫_ℝ ∂round n := by
  let μ := round n
  let T := smoothComplementTensor hn h
  let q := ρ*f
  let dq x := ρ x • gradS f x+f x • gradS ρ x
  let U := ρ*m
  let dU x := ρ x • dm x+m x • gradS ρ x
  have hq : VolumeHOne q dq := by
    have hfJ : VolumeHOne f (gradS f) := by
      refine ⟨memLp_roundSupport (round_support n) hf.continuous,
        memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous,fun _ => f,
        fun _ => hf,?_ ,?_⟩ <;> simp
    exact volumeHOne_congr_ae (volumeHOne_mul_smooth hfJ h.1)
      (Eventually.of_forall fun x => mul_comm (f x) (ρ x)) EventuallyEq.rfl
  have hUJ : VolumeHOne U dU := volumeHOne_congr_ae (volumeHOne_mul_smooth hm h.1)
    (Eventually.of_forall fun x => mul_comm (m x) (ρ x)) EventuallyEq.rfl
  have hV : ∀ᵐ x ∂μ, U x=ξ x*q x := hVal.mono fun x hx => by
    change ρ x*m x=ξ x*(ρ x*f x)
    rw [hx]
    ring
  have hDerivative : ∀ᵐ x ∂μ, dU x-ξ x • dq x=q x • dξ x := by
    filter_upwards [hVal,hGrad] with x hv hd
    change ρ x • dm x+m x • gradS ρ x-ξ x • (ρ x • gradS f x+f x • gradS ρ x) =
      (ρ x*f x) • dξ x
    rw [hv,smul_add,smul_smul,smul_smul,show ξ x*f x=f x*ξ x by ring,add_sub_add_right_eq_sub,
      ← smul_smul,← smul_smul,smul_comm (ξ x) (ρ x) (gradS f x),← smul_sub,hd]
  obtain ⟨ZL,N,L,hZL,hN,hL,hSplit⟩ :=
    weak_corrected_curl_identity_data hn T s y hq hUJ hξ hB hb hV hDerivative
  have hZA : roundGraphCorrectedTensor A h.2.1.continuous s y =ᵐ[μ]
      (fun x => Geometry.tensorCoordinates (s • roundH2Hess y x+q x • T.val x)) := by
    filter_upwards [roundGraphCorrectedTensor_ae h.2.1.continuous s y,hCharge] with x hx hy
    rw [hx,hy]
    rfl
  obtain ⟨N',hN',hPair⟩ := weak_normal_charge_tensor_exists hn h hm
  have hN_eq : N=N' := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hN,hN'] with x h1 h2
    rw [h1,h2]
    change (ρ x*m x) • Geometry.tensorCoordinates (complement A x) =
      Geometry.tensorCoordinates ((ρ x*m x) • complement A x)
    rw [map_smul]
  have hWedge : ∀ᵐ x ∂μ, wedgeRankThree (dU x-ξ x • dq x) (T.val x) =
      ρ x • wedgeRankThree (f x • dξ x) (complement A x) := by
    filter_upwards [hDerivative] with x hx
    rw [hx]
    change (wedgeTensorFirstLinear (complement A x)) ((ρ x*f x) • dξ x) =
      ρ x • (wedgeTensorFirstLinear (complement A x)) (f x • dξ x)
    rw [map_smul,map_smul,smul_smul]
  refine ⟨ZL,L,Lp.ext (hZL.trans hZA.symm),?_,?_⟩
  · filter_upwards [hL,hZA] with x hx hy
    rw [hx,hy]
  · intro Y
    obtain ⟨hI₁,hI₂,hI₃,hE⟩ := hSplit Y.val (smoothRankThree Y)
    have he : (fun x => ⟪Y.val x,wedgeRankThree (dU x-ξ x • dq x) (T.val x)⟫_ℝ) =ᵐ[μ]
        (fun x => ρ x*⟪Y.val x,wedgeRankThree (f x • dξ x) (complement A x)⟫_ℝ) :=
      hWedge.mono fun x hx => by
        change ⟪Y.val x,wedgeRankThree (dU x-ξ x • dq x) (T.val x)⟫_ℝ =
          ρ x*⟪Y.val x,wedgeRankThree (f x • dξ x) (complement A x)⟫_ℝ
        rw [hx,real_inner_smul_right]
    refine ⟨hI₁,hI₂.congr he,hI₃,?_⟩
    rw [← hPair Y,← hN_eq,hE]
    congr 1
    apply integral_congr_ae
    filter_upwards [hWedge] with x he
    rw [he,real_inner_smul_right]
    rfl

end YauGap.Endpoint
