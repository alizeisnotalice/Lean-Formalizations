module

public import Gap.Recovery.ActualCommonRestrictedScore

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Moving Selection Endpoint Heat
open scoped ENNReal InnerProductSpace

private theorem band_index_gaussian {c C u s : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hu : 0 < u) (hs : 0 < s) (j : ℤ)
    (hj : (2:ℝ)^j ≤ u/s ∧ u/s < 2^(j+1)) :
    let R := |Real.log c|+|Real.log C|+Real.log 2
    let d := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log u)
    Real.exp (-(d^2/245760000)) ≤
      Real.exp (R^2/245760000)*Real.exp (-(Real.log 2)^2*(j:ℝ)^2/491520000) := by
  let R := |Real.log c|+|Real.log C|+Real.log 2
  let d := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log u)
  let z := Real.log (u/s)
  let b := Real.log 2
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hR : 0 ≤ R := by unfold R; positivity [hb]
  have hd : 0 ≤ d := le_max_left _ _
  have hdlo : Real.log c-z ≤ d := by
    unfold d logBandDistance z
    rw [Real.log_mul hc.ne' hs.ne',Real.log_div hu.ne' hs.ne']
    exact (le_of_eq (by ring : Real.log c-(Real.log u-Real.log s) = Real.log c+Real.log s-Real.log u)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hdhi : z-Real.log C ≤ d := by
    unfold d logBandDistance z
    rw [Real.log_mul hC.ne' hs.ne',Real.log_div hu.ne' hs.ne']
    exact (le_of_eq (by ring : Real.log u-Real.log s-Real.log C = Real.log u-(Real.log C+Real.log s))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hJ₁ := (Real.log_le_log_iff (zpow_pos (by norm_num : (0:ℝ) < 2) j) (div_pos hu hs)).mpr hj.1
  have hJ₂ := (Real.log_lt_log_iff (div_pos hu hs) (zpow_pos (by norm_num : (0:ℝ) < 2) (j+1))).mpr hj.2
  rw [Real.log_zpow] at hJ₁ hJ₂
  simp only [Int.cast_add,Int.cast_one] at hJ₂
  have hAbs : |(j:ℝ)*b| ≤ d+R := by
    apply abs_le.mpr
    constructor
    · unfold R b z at *
      nlinarith only [hJ₂,hdlo,neg_le_abs (Real.log c),abs_nonneg (Real.log C)]
    · unfold R b z at *
      linarith only [hJ₁,hdhi,le_abs_self (Real.log C),abs_nonneg (Real.log c),hb.le]
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  rw [sq_abs,mul_pow] at hSq
  change Real.exp (-(d^2/245760000))≤Real.exp (R^2/245760000)*Real.exp (-b^2*(j:ℝ)^2/491520000)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hSq,sq_nonneg (d-R)]

/-- Formula (M:12) on every actual dyadic band and fractional heat
interval of the common weight. The Gaussian exponent is absolute. -/
theorem actual_common_score_m12 {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (S : CommonPhysicalSources hn p pair s ι), 0 < s →
      ∀ {t : ℝ}, 0 < t → 2*t ≤ S.U →
      (C*Real.exp 2)*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1 →
      ∀ {h : ℝ}, 0 < h → h ≤ 1/2 → ∀ {x : Amb n}, ‖x‖ = Real.sqrt n →
      ∀ j : ℤ, x ∈ dyadicBand s S.scale j t →
      let σ := S.law.restrict (centralBand c C s S.scale t)
      (∫ r in h*t..2*h*t, ∫ y,normalHeatScore A r x y ∂σ) ≤
        K*(s/t)*h^(-(51/100 : ℝ))*Real.exp (-(Real.log 2)^2*(j:ℝ)^2/491520000) := by
  obtain ⟨D,hD,hScore⟩ := actual_common_restricted_normalScore hc hcc
  let c₁ := c/Real.exp 2
  let C₁ := C*Real.exp 2
  let R := |Real.log c₁|+|Real.log C₁|+Real.log 2
  let K := D*Real.exp (R^2/245760000)
  refine ⟨K,by unfold K; positivity,?_⟩
  intro n hn ρ A p pair s ι S hs t ht htU hSmall h hh hhalf x hx j hj
  have ha : 0 < h*t := mul_pos hh ht
  have haT : 2*(h*t) ≤ t := by nlinarith only [mul_le_mul_of_nonneg_right hhalf ht.le]
  have hBig := hScore hn S hs ht htU hSmall ha haT hx
  let d := logBandDistance (Real.log (c₁*s)) (Real.log (C₁*s)) (Real.log (S.scale t x))
  have hz : 0 < S.scale t x := (S.temporal hs hx ht htU).1
  have hGauss := band_index_gaussian (div_pos hc (Real.exp_pos 2))
    (mul_pos (hc.trans_le hcc) (Real.exp_pos 2)) hz hs j hj
  change Real.exp (-(d^2/245760000)) ≤ _ at hGauss
  have hRatio : (t/(h*t))^(51/100 : ℝ) = h^(-(51/100:ℝ)) := by
    rw [show t/(h*t)=h⁻¹ by field_simp,Real.inv_rpow hh.le,Real.rpow_neg hh.le]
  rw [hRatio] at hBig
  change (∫ r in h*t..2*h*t, ∫ y,normalHeatScore A r x y ∂S.law.restrict (centralBand c C s S.scale t)) ≤ _
  rw [show 2*h*t = 2*(h*t) by ring]
  refine hBig.trans ((mul_le_mul_of_nonneg_left hGauss (by positivity)).trans_eq ?_)
  unfold K R
  ring

end YauGap.Recovery
