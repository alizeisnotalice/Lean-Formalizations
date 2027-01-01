module

public import Gap.Angular.ActualCurlBandPair
public import Gap.Angular.RankThreeBandTrace

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Recovery YauGap.Selection

/-- The one-band squared dual estimate from scalar and rank-three traces
of the actual obstacle weight. The bound retains the exact local corrected
Hessian, physical gradient and intrinsic obstacle derivative energies. -/
theorem local_weak_curl_cost_of_traces {ε b M g K : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) (hg : 0 ≤ g) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (hn : 2 ≤ n) (ρ : Amb n → ℝ) (A : Amb n → End n)
      (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ) (hs : 0 < s) (u q y : RoundDomain n)
      (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
      (hXq : ∀ᵐ z ∂weighted ρ, |weightedH2X p h.1.continuous s q z| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ z ∂weighted ρ, max
        (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph (by omega) p h (ε^2) q) z)
        (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0),
    let hn₀ : 0 < n := by omega
    let W := obstacleWeight b (weightedH2Value p u)
    let T x := ρ x • complement A x
    let Z x := s • roundH2Hess y x+weightedH2Value p q x • T x
    let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
    ∃ P : smoothTensorLTwoSpace n,
      (P : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ W x • tensorCoordinates (T x)) ∧
      ∀ {t G r : ℝ}, 0 < t → t ≤ 1 → 0 ≤ G → G*Real.sqrt t ≤ g → 0 ≤ r →
      ∀ (S : Set (Amb n)), MeasurableSet S →
      (∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η → (∀ x ∉ S, η x = 0) →
        (∫ x,W x*η x^2 ∂weighted ρ) ≤ K*r*s*scalarFirstEnergy t η) →
      (∀ Y : SmoothRankThreeFields n, TangentRankThree Y.val →
        (∫ x in S, W x*‖Y.val x‖^2 ∂weighted ρ) ≤ K*r*s*‖rankThreeSobolevJet n t Y‖^2) →
      let J := (∫ x in S,hsSq (Z x) ∂round n)+
        s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+s*(∫ x in S,E x ∂weighted ρ)
      ∀ {χ ζ : Amb n → ℝ}, ∀ hχ : ContDiff ℝ ∞ χ, ContDiff ℝ ∞ ζ →
      (∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1) →
      (∀ x, ‖x‖ = Real.sqrt n → ‖gradS χ x‖ ≤ G) →
      (∀ x, ‖x‖ = Real.sqrt n → |ζ x| ≤ 1) →
      (∀ x ∉ S, χ x = 0) → (∀ x ∉ S, ζ x = 0) → (∀ x, ζ x*χ x = χ x) →
      (∀ x, ‖x‖ = Real.sqrt n → χ x • gradS ζ x = 0) →
      ∀ F : SmoothRankThreeFields n, TangentRankThree F.val →
      ((curlAgainstSmooth hn₀ (hχ.smul (smoothRankThree F))) P)^2 ≤
        C*(1+r)*J*‖rankThreeSobolevJet n t F‖^2 := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hData⟩ := actual_curl_local_four_term_cost hε hε₁ hb hM
  let D := b⁻¹*M^4
  let Cσ := 3*(1+g)*D+2*Real.sqrt ((C₀+C₁*K)*(2+2*g^2))+Real.sqrt (8*K)*(1+g)+2*D*(1+g)
  have hD : 0 ≤ D := by unfold D; positivity
  have hCσ : 0 ≤ Cσ := by unfold Cσ; positivity
  refine ⟨Cσ^2,sq_nonneg _,?_⟩
  intro n hn ρ A p h s hs u q y hq hXq hq₀ hu
  have hn₀ : 0 < n := by omega
  obtain ⟨P,hP,hCost⟩ := hData n hn ρ A p h s hs u q y hq hXq hq₀ hu
  refine ⟨P,hP,?_⟩
  intro t G r ht ht₁ hG hGg hr S hS hScalar hTensor
  let W := obstacleWeight b (weightedH2Value p u)
  let T x := ρ x • complement A x
  let Z x := s • roundH2Hess y x+weightedH2Value p q x • T x
  let E x := obstacleRelativeEnergy b p A u x+b⁻¹^2*M^4*⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ
  let B₁ := ∫ x in S,hsSq (Z x) ∂round n
  let B₂ := ∫ x in S,‖roundH2Gradient y x‖^2 ∂round n
  let B₃ := ∫ x in S,E x ∂weighted ρ
  let J := B₁+s^2*t*B₂+s*B₃
  change ∀ {χ ζ : Amb n → ℝ}, ∀ hχ : ContDiff ℝ ∞ χ, ContDiff ℝ ∞ ζ →
      (∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1) →
      (∀ x, ‖x‖ = Real.sqrt n → ‖gradS χ x‖ ≤ G) →
      (∀ x, ‖x‖ = Real.sqrt n → |ζ x| ≤ 1) →
      (∀ x ∉ S, χ x = 0) → (∀ x ∉ S, ζ x = 0) → (∀ x, ζ x*χ x = χ x) →
      (∀ x, ‖x‖ = Real.sqrt n → χ x • gradS ζ x = 0) →
      ∀ F : SmoothRankThreeFields n, TangentRankThree F.val →
      ((curlAgainstSmooth hn₀ (hχ.smul (smoothRankThree F))) P)^2 ≤
        Cσ^2*(1+r)*J*‖rankThreeSobolevJet n t F‖^2
  intro χ ζ hχ hζ hχ₀ hχ₁ hζ₀ hχS hζS hVal hGrad F hFT
  have hKr : 0 ≤ K*r := mul_nonneg hK hr
  have hRaw := hCost ht ht₁ hG hKr S hS hScalar hχ hζ hχ₀ hχ₁ hζ₀ hχS hζS hVal hGrad F hFT
  let Y := rankThreeSmoothMul hχ F
  let L := ‖rankThreeSobolevJet n t F‖
  let LY := ‖rankThreeSobolevJet n t Y‖
  have hYT : TangentRankThree Y.val := by
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hFT x hx
    change (∀ a b, rankThreePair (χ x • F.val x) x a b = 0) ∧
      (∀ a b, rankThreePair (χ x • F.val x) a x b = 0) ∧
      (∀ a b, rankThreePair (χ x • F.val x) a b x = 0)
    exact ⟨fun a b ↦ by rw [rankThreePair_smul,h₁,smul_zero],
      fun a b ↦ by rw [rankThreePair_smul,h₂,smul_zero],
      fun a b ↦ by rw [rankThreePair_smul,h₃,smul_zero]⟩
  have hTet := hTensor Y hYT
  have hMt := rankThree_local_mass_le_jet hn₀ ht ht₁ Y hYT S
  have hLmul := rankThreeSmoothMul_jet_bound hn₀ ht hχ hG hχ₀ hχ₁ F
  rw [rankThreeSobolevJet_norm ht.le Y] at hLmul
  have hLY : LY ≤ (1+g)*L := by
    dsimp only [LY,L]
    rw [rankThreeSobolevJet_norm ht.le Y]
    exact hLmul.trans (mul_le_mul_of_nonneg_right (add_le_add_right hGg 1) (norm_nonneg _))
  have hB₁ : 0 ≤ B₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have hB₂ : 0 ≤ B₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hB₃ : 0 ≤ B₃ := integral_nonneg_of_ae (ae_restrict_of_ae (by
    filter_upwards [obstacleRelativeEnergy_nonneg p h u b,h.2.2.1.2.1] with x hx hxR
    exact add_nonneg hx (mul_nonneg (by positivity) ((h.2.2.2 x hxR).2.1.2.2.1 _))))
  have hJ₁ : B₁ ≤ J := by
    dsimp only [J]
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg s) ht.le) hB₂,mul_nonneg hs.le hB₃]
  have hJ₂ : s^2*t*B₂ ≤ J := by dsimp [J]; linarith only [hB₁,mul_nonneg hs.le hB₃]
  have hJ₃ : s*B₃ ≤ J := by dsimp [J]; linarith only [hB₁,mul_nonneg (mul_nonneg (sq_nonneg s) ht.le) hB₂]
  have hJ : 0 ≤ J := hB₁.trans hJ₁
  have hRoot : 1 ≤ Real.sqrt (1+r) := by rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]; linarith
  have hGsq : t*G^2 ≤ g^2 := by
    have hh := pow_le_pow_left₀ (mul_nonneg hG (Real.sqrt_nonneg t)) hGg 2
    simpa only [mul_pow,Real.sq_sqrt ht.le,mul_comm] using hh
  have hRawA : 3*(1+G*Real.sqrt t)*D ≤ (3*(1+g)*D)*Real.sqrt (1+r) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hGg 1) (by norm_num : 0 ≤ (3:ℝ))) hD).trans ?_
    exact le_mul_of_one_le_right (by positivity) hRoot
  have hRawB : 2*Real.sqrt ((C₀+C₁*(K*r))*(2+2*t*G^2)) ≤
      (2*Real.sqrt ((C₀+C₁*K)*(2+2*g^2)))*Real.sqrt (1+r) := by
    have hLeft : C₀+C₁*(K*r) ≤ (C₀+C₁*K)*(1+r) := by
      nlinarith only [hC₀,mul_nonneg hC₀ hr,mul_nonneg hC₁ hK]
    have hh := mul_le_mul hLeft (by linarith only [hGsq] : 2+2*(t*G^2) ≤ 2+2*g^2)
      (by positivity : 0 ≤ 2+2*(t*G^2)) (by positivity : 0 ≤ (C₀+C₁*K)*(1+r))
    have hProd : (C₀+C₁*(K*r))*(2+2*t*G^2) ≤ ((C₀+C₁*K)*(2+2*g^2))*(1+r) := by
      convert hh using 1 <;> ring
    calc
      _ ≤ 2*Real.sqrt (((C₀+C₁*K)*(2+2*g^2))*(1+r)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hProd) (by norm_num)
      _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ (C₀+C₁*K)*(2+2*g^2))]; ring
  have hFirst : (3*(1+G*Real.sqrt t)*D+2*Real.sqrt ((C₀+C₁*(K*r))*(2+2*t*G^2)))*Real.sqrt B₁*L ≤
      (3*(1+g)*D+2*Real.sqrt ((C₀+C₁*K)*(2+2*g^2)))*Real.sqrt (1+r)*Real.sqrt J*L := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (Real.sqrt_le_sqrt hJ₁) (Real.sqrt_nonneg _) (by positivity)) (norm_nonneg _)
    convert add_le_add hRawA hRawB using 1
    ring
  have hSecond : Real.sqrt 8*Real.sqrt B₃*Real.sqrt (∫ x in S,W x*‖Y.val x‖^2 ∂weighted ρ) ≤
      (Real.sqrt (8*K)*(1+g))*Real.sqrt (1+r)*Real.sqrt J*L := by
    have hT' := Real.sqrt_le_sqrt hTet
    change _ ≤ Real.sqrt (K*r*s*LY^2) at hT'
    rw [Real.sqrt_mul (by positivity : 0 ≤ K*r*s),Real.sqrt_sq (norm_nonneg _)] at hT'
    have hM := mul_le_mul_of_nonneg_left hT' (by positivity : 0 ≤ Real.sqrt 8*Real.sqrt B₃)
    have hSm := Real.sqrt_le_sqrt hJ₃
    rw [Real.sqrt_mul hs.le] at hSm
    have hZ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) : r ≤ 1+r))
      (Real.sqrt_nonneg (8*K))
    calc
      _ ≤ Real.sqrt 8*Real.sqrt B₃*(Real.sqrt (K*r*s)*LY) := hM
      _ = (Real.sqrt (8*K)*Real.sqrt r)*(Real.sqrt s*Real.sqrt B₃)*LY := by
        rw [Real.sqrt_mul hKr,Real.sqrt_mul hK,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
        ring
      _ ≤ (Real.sqrt (8*K)*Real.sqrt (1+r))*Real.sqrt J*((1+g)*L) :=
        mul_le_mul (mul_le_mul hZ hSm (by positivity) (by positivity)) hLY (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hThird : s*(2*D)*Real.sqrt B₂*Real.sqrt (∫ x in S,‖Y.val x‖^2 ∂round n) ≤
      (2*D*(1+g))*Real.sqrt (1+r)*Real.sqrt J*L := by
    have hM' := Real.sqrt_le_sqrt hMt
    change _ ≤ Real.sqrt (t*LY^2) at hM'
    rw [Real.sqrt_mul ht.le,Real.sqrt_sq (norm_nonneg _)] at hM'
    have hSm := Real.sqrt_le_sqrt hJ₂
    rw [Real.sqrt_mul (by positivity : 0 ≤ s^2*t), Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le] at hSm
    refine (mul_le_mul_of_nonneg_left hM' (by positivity : 0 ≤ s*(2*D)*Real.sqrt B₂)).trans ?_
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hSm (by positivity : 0 ≤ 2*D)) hLY (norm_nonneg _) (by positivity)
    calc
      _ = (2*D)*(s*Real.sqrt t*Real.sqrt B₂)*LY := by ring
      _ ≤ (2*D)*Real.sqrt J*((1+g)*L) := hh
      _ = (2*D*(1+g))*Real.sqrt J*L := by ring
      _ ≤ _ := by
        have hk : (2*D*(1+g))*(Real.sqrt J*L) ≤
            ((2*D*(1+g))*Real.sqrt (1+r))*(Real.sqrt J*L) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hRoot)
            (mul_nonneg (Real.sqrt_nonneg J) (norm_nonneg _))
        calc
          _ = (2*D*(1+g))*(Real.sqrt J*L) := by ring
          _ ≤ _ := hk.trans_eq (by ring)
  have hBound : |(curlAgainstSmooth hn₀ (hχ.smul (smoothRankThree F))) P| ≤
      Cσ*Real.sqrt (1+r)*Real.sqrt J*L :=
    hRaw.trans ((add_le_add (add_le_add hFirst hSecond) hThird).trans_eq (by unfold Cσ; ring))
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hBound 2
  rw [sq_abs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+r),Real.sq_sqrt hJ] at hSq
  exact hSq

end YauGap.Geometry
