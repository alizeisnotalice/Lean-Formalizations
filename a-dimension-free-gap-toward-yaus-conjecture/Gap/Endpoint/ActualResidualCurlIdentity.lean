module

public import Gap.Endpoint.ActualResidualJet
public import Gap.Angular.WeakCorrectedCurlInput
public import Gap.Angular.WeakFirstJetLinear
public import Gap.Angular.WeakSampledCurlIdentity

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal InnerProductSpace

/-- Exact differentiated normal charge of the second-marker residual
under multiplication by a bounded weak first jet. The corrected
tensor is the physical graph tensor of (-δF). -/
theorem actual_second_marker_residual_curl_identity {n : ℕ} (hn : 0 < n)
    {ρ w m : Amb n → ℝ} {A : Amb n → End n} {dw dm : Amb n → Amb n}
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s δ B : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hB : 0 ≤ B)
    (W : Lp ℝ 2 (weighted ρ)) (hW : W =ᵐ[weighted ρ] w)
    (hw : VolumeHOne w dw) (hwB : ∀ᵐ x ∂round n, w x ∈ Icc 0 1)
    (hm : VolumeHOne m dm) (hmB : ∀ᵐ x ∂round n, |m x| ≤ B) :
    let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm W
    let y := (-δ) • F
    let e := roundH2Value F-w
    let PiE x := (ρ x*e x) • complement A x
    let Z x := s • roundH2Hess y x+PiE x
    let C x := (-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x)
    ∃ ZL N L : smoothTensorLTwoSpace n,
      (ZL : Lp (TensorCoordinates n) 2 (round n)) =
        roundGraphCorrectedTensor A h.2.1.continuous s y ∧
      (N : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n]
        (fun x => m x • Geometry.tensorCoordinates (PiE x)) ∧
      (L : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n]
        (fun x => m x • roundGraphCorrectedTensor A h.2.1.continuous s y x) ∧
      ∀ Y : Amb n → RankThree n, ∀ hY : ContDiff ℝ ∞ Y,
        Integrable (fun x => ⟪Y x,wedgeRankThree (dm x) (Z x)⟫_ℝ) (round n) ∧
        Integrable (fun x => ⟪Y x,wedgeRankThree (dm x) (PiE x)⟫_ℝ) (round n) ∧
        Integrable (fun x => s*m x*⟪Y x,C x⟫_ℝ) (round n) ∧
        curlAgainstSmooth hn hY N = curlAgainstSmooth hn hY L -
          ∫ x, ⟪Y x,wedgeRankThree (dm x) (Z x)⟫_ℝ -
            ⟪Y x,wedgeRankThree (dm x) (PiE x)⟫_ℝ+s*m x*⟪Y x,C x⟫_ℝ ∂round n := by
  let μ := round n
  let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm W
  let y := (-δ) • F
  let e := roundH2Value F-w
  let de := roundH2Gradient F-dw
  let q := ρ*e
  let dq x := ρ x • de x+e x • gradS ρ x
  let U := m*q
  let dU x := q x • dm x+m x • dq x
  let T := smoothComplementTensor hn h
  obtain ⟨he,heB,hEq⟩ := actual_second_marker_residual_jet hn p h hs hδ W hW hw hwB
  have hq : VolumeHOne q dq := volumeHOne_congr_ae (volumeHOne_mul_smooth he h.1)
    (Eventually.of_forall fun x => mul_comm (e x) (ρ x)) EventuallyEq.rfl
  obtain ⟨R,hR⟩ := norm_ae_bounded_round (round_support n) h.1.continuous.continuousOn
  have hR₀ : 0 ≤ R := by obtain ⟨z,hz⟩ := hR.exists; exact (norm_nonneg _).trans hz
  have hqB : ∀ᵐ x ∂μ, |q x| ≤ R := by
    filter_upwards [hR,heB] with x hx he
    change |ρ x*e x| ≤ R
    rw [mul_comm,abs_mul]
    exact ((mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans_eq (one_mul _)).trans
      (by simpa only [Real.norm_eq_abs] using hx)
  have hU : VolumeHOne U dU := volumeHOne_mul_bounded hm hq hB hR₀ hmB hqB
  have hDu : ∀ᵐ x ∂μ, dU x-m x • dq x=q x • dm x :=
    Eventually.of_forall fun x => add_sub_cancel_right _ _
  obtain ⟨ZL,N,L,hZ,hN,hL,hCurl⟩ := weak_corrected_curl_identity_data hn T s y hq hU hm hB hmB
    (Eventually.of_forall fun _ => rfl) hDu
  have hZ' : roundGraphCorrectedTensor A h.2.1.continuous s y =ᵐ[μ]
      (fun x => Geometry.tensorCoordinates (s • roundH2Hess y x+q x • T.val x)) := by
    filter_upwards [roundGraphCorrectedTensor_ae h.2.1.continuous s y,hEq] with x hx hqx
    rw [hx,hqx]
    rfl
  have hzEq : (ZL : Lp (TensorCoordinates n) 2 μ) =
      roundGraphCorrectedTensor A h.2.1.continuous s y := Lp.ext (hZ.trans hZ'.symm)
  have hPiWedge : ∀ x, wedgeRankThree (dU x-m x • dq x) (T.val x) =
      wedgeRankThree (dm x) ((ρ x*e x) • complement A x) := by
    intro x
    rw [add_sub_cancel_right]
    change wedgeRankThree ((ρ x*e x) • dm x) (T.val x) = _
    have hwedge : wedgeRankThree ((ρ x*e x) • dm x) (T.val x) =
        wedgeRankThree (dm x) ((ρ x*e x) • complement A x) := by
      apply PiLp.ext
      rintro ⟨i,j,k⟩
      let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
      change wedgeTensor ((ρ x*e x) • dm x) (complement A x) (b i) (b j) (b k) =
        wedgeTensor (dm x) ((ρ x*e x) • complement A x) (b i) (b j) (b k)
      rw [wedgeTensor_smul]
      simp only [wedgeTensor,real_inner_smul_left]
      ring
    exact hwedge
  refine ⟨ZL,N,L,hzEq,?_,?_,?_⟩
  · refine hN.trans (Eventually.of_forall fun x => ?_)
    change (m x*(ρ x*e x)) • Geometry.tensorCoordinates (complement A x) =
      m x • Geometry.tensorCoordinates ((ρ x*e x) • complement A x)
    rw [map_smul,smul_smul]
  · filter_upwards [hL,hZ'] with x hx hz
    rw [hx,hz]
  · intro Y hY
    obtain ⟨hA,hB,hC,hcurl⟩ := hCurl Y hY
    simp_rw [hPiWedge] at hB hcurl
    exact ⟨hA,hB,hC,hcurl⟩

end YauGap.Endpoint
