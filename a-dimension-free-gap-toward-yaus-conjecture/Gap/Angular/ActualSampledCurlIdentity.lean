module

public import Gap.Angular.WeakSampledCurlIdentity
public import Gap.Angular.ActualDyadicRatioMultiplier

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual weak Bellman weight in (W14) has the distributional
decomposition with the literal physical corrected Hessian and complement. -/
theorem actual_weak_corrected_curl_band_data {ε b M : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (n : ℕ) (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
      (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ) (hs : 0 < s)
      (u q y : RoundDomain n)
      (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
      (hXq : ∀ᵐ z ∂weighted ρ, |weightedH2X p h.1.continuous s q z| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ z ∂weighted ρ, max
        (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
        (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0),
    let W := obstacleWeight b (weightedH2Value p u)
    let dW := obstacleWeightedGrad b p u
    let q₀ := weightedH2Value p q
    let dq := roundH2Gradient q
    let ξ x := W x/q₀ x
    let T x := ρ x • complement A x
    let Z x := s • roundH2Hess y x+q₀ x • T x
    let C x := (-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x)
    ∃ dξ : Amb n → Amb n, VolumeHOne ξ dξ ∧
      (∀ᵐ x ∂weighted ρ, |ξ x| ≤ b⁻¹*W x) ∧
      (∀ᵐ x ∂round n, |ξ x| ≤ b⁻¹*M^4) ∧
      (∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η →
        (∫ x,η x^2*‖dξ x‖^2 ∂round n) ≤ (C₁/s)*(∫ x,W x*η x^2 ∂weighted ρ) +
          C₀*(∫ x,‖gradS η x‖^2 ∂round n)) ∧
      ∃ ZL P K : smoothTensorLTwoSpace n,
        (ZL : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ tensorCoordinates (Z x)) ∧
        (P : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ W x • tensorCoordinates (T x)) ∧
        (K : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ ξ x • tensorCoordinates (Z x)) ∧
        ∀ F : Amb n → RankThree n, ∀ hF : ContDiff ℝ ∞ F,
          Integrable (fun x ↦ ⟪F x,wedgeRankThree (dξ x) (Z x)⟫_ℝ) (round n) ∧
          Integrable (fun x ↦ ⟪F x,wedgeRankThree (dW x-ξ x • dq x) (T x)⟫_ℝ) (round n) ∧
          Integrable (fun x ↦ s*ξ x*⟪F x,C x⟫_ℝ) (round n) ∧
          curlAgainstSmooth hn hF P = curlAgainstSmooth hn hF K -
            (∫ x, ⟪F x,wedgeRankThree (dξ x) (Z x)⟫_ℝ -
              ⟪F x,wedgeRankThree (dW x-ξ x • dq x) (T x)⟫_ℝ +
              s*ξ x*⟪F x,C x⟫_ℝ ∂round n) := by
  obtain ⟨C₀,C₁,h₀,h₁,hRatio⟩ := actual_ratio_multiplier_before_trace hε hε₁ hb hM
  refine ⟨C₀,C₁,h₀,h₁,?_⟩
  intro n hn ρ A p h s hs u q y hq hXq hq₀ hu
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let q₀ := weightedH2Value p q
  let ξ x := W x/q₀ x
  let T := smoothTensorScalarMul h.1 (smoothComplementTensor hn h)
  obtain ⟨dξ,hξ,hGrad,hBound,hMul⟩ := hRatio n hn ρ A p h s hs u q hq hXq hq₀ hu
  have hUq := obstacle_solution_below hn p h hs.le hε.le hu
  have huM : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ M := by
    filter_upwards [hUq,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hW := obstacle_volumeHOne_actual p u b M huM
  have hab : round n ≪ weighted ρ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hV : q₀ =ᵐ[round n] roundH2Value q := hab (p.volumeToWeighted_ae (roundH2Value q))
  have hqM : ∀ᵐ x ∂round n, |roundH2Value q x| ≤ M := by
    filter_upwards [hV,hab hq] with x hx hy
    rw [← hx]
    exact hy
  have hqH : VolumeHOne q₀ (roundH2Gradient q) :=
    volumeHOne_congr_ae (roundDomain_volumeHOne_bounded q hqM) hV.symm (EventuallyEq.rfl)
  have hVal : ∀ᵐ x ∂round n, W x=ξ x*q₀ x := by
    filter_upwards [hab hUq] with x hx
    change W x = (W x/q₀ x)*q₀ x
    by_cases hxq : q₀ x = 0
    · have hx' : weightedH2Value p u x ≤ 0 := hxq ▸ hx
      have hz : max (weightedH2Value p u x-b) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (hx'.trans hb.le))
      simp [W,obstacleWeight,hz,hxq]
    · field_simp
  have hBound' : ∀ᵐ x ∂round n, |ξ x| ≤ b⁻¹*M^4 := by
    filter_upwards [hab huM,hab hBound] with x hx hy
    refine hy.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hb.le))
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [hx,hb.le]) hM) 4
  obtain ⟨ZL,P,K,hZL,hP,hK,hC⟩ := weak_corrected_curl_identity_data hn T s y hqH hW hξ
    (mul_nonneg (inv_nonneg.mpr hb.le) (pow_nonneg hM _)) hBound' hVal hGrad
  exact ⟨dξ,hξ,hBound,hBound',hMul,ZL,P,K,hZL,hP,hK,hC⟩

/-- The actual weak Bellman weight in (W14) has the distributional
decomposition with the literal physical corrected Hessian and complement. -/
theorem actual_weak_corrected_curl_identity (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M)
    (u q y : RoundDomain n)
    (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
    (hXq : ∀ᵐ z ∂weighted ρ, |weightedH2X p h.1.continuous s q z| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ z ∂weighted ρ, max
      (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
      (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0) :
    let W := obstacleWeight b (weightedH2Value p u)
    let dW := obstacleWeightedGrad b p u
    let q₀ := weightedH2Value p q
    let dq := roundH2Gradient q
    let ξ x := W x/q₀ x
    let T x := ρ x • complement A x
    let Z x := s • roundH2Hess y x+q₀ x • T x
    let C x := (-(n:ℝ)⁻¹) • wedgeRankThree (roundH2Gradient y x) (proj x)
    ∃ dξ : Amb n → Amb n, VolumeHOne ξ dξ ∧
      ∃ P K : smoothTensorLTwoSpace n,
        (P : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ W x • tensorCoordinates (T x)) ∧
        (K : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ ξ x • tensorCoordinates (Z x)) ∧
        ∀ F : Amb n → RankThree n, ∀ hF : ContDiff ℝ ∞ F,
          curlAgainstSmooth hn hF P = curlAgainstSmooth hn hF K -
            (∫ x, ⟪F x,wedgeRankThree (dξ x) (Z x)⟫_ℝ -
              ⟪F x,wedgeRankThree (dW x-ξ x • dq x) (T x)⟫_ℝ +
              s*ξ x*⟪F x,C x⟫_ℝ ∂round n) := by
  obtain ⟨_,_,_,_,hData⟩ := actual_weak_corrected_curl_band_data hε hε₁ hb hM
  obtain ⟨dξ,hξ,_,_,_,ZL,P,K,hZL,hP,hK,hC⟩ := hData n hn ρ A p h s hs u q y hq hXq hq₀ hu
  exact ⟨dξ,hξ,P,K,hP,hK,fun F hF ↦ (hC F hF).2.2.2⟩

end YauGap.Geometry
