module

public import Gap.Moving.ActualBandHeat
public import Gap.Recovery.CommonDensityTrace

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Heat YauGap.Recovery

/-- The original local trace bound (W:10) for the dyadic band of the true
Bellman weight. The time threshold is numerical. -/
theorem actual_dyadic_band_trace {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) (htSmall : (2^53 : ℝ)*Real.exp 1920000*t^24 ≤ 1)
    {j : ℤ} (hj : (2 : ℝ)^j ≤ (t^24)⁻¹) {F : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
    let C := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(48*Real.exp 1935000)
    (∫ x in dyadicBand s v j t, F x^2 ∂σ) ≤
      C*(2 : ℝ)^j*s*(∫ x, t⁻¹*F x^2+‖gradS F x‖^2 ∂round n) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let μ := σ₀.restrict (dyadicBand s v j t)
  let c₀ := (2 : ℝ)^j
  let C₀ := (2 : ℝ)^(j+1)
  let ν := σ₀.restrict (centralBand c₀ C₀ s v t)
  let B := 24*C₀*Real.exp 1935000*(s/t)
  let D := B*t^(3/4 : ℝ)
  have hc₀ : 0 < c₀ := zpow_pos (by norm_num) _
  have hC : C₀ = 2*c₀ := by dsimp only [C₀,c₀]; rw [zpow_add₀ (by norm_num),zpow_one,mul_comm]
  have hcc : c₀ ≤ C₀ := by rw [hC]; linarith only [hc₀]
  have hC₀ := hc₀.trans_le hcc
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbound := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [Measure.smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hbound
  have hσ₀ := obstacleMeasure_support p pair u b
  have hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae hσ₀
  have hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n := ae_restrict_of_ae hσ₀
  have hμν : μ ≤ ν := by
    apply Measure.restrict_mono_set
    intro x hx
    change c₀ ≤ v t x/s ∧ v t x/s < C₀ at hx
    exact ⟨(le_div_iff₀ hs).mp hx.1,(div_lt_iff₀ hs).mp hx.2 |>.le⟩
  have hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1 := by
    have ht24 : 0 < t^24 := pow_pos ht _
    have he : (t^24)⁻¹*t^48 = t^24 := by
      rw [show t^48 = t^24*t^24 by ring,← mul_assoc,inv_mul_cancel₀ ht24.ne',one_mul]
    have hC' : C₀ ≤ 2*(t^24)⁻¹ := hC ▸ (mul_le_mul_of_nonneg_left hj (by norm_num))
    have h' := mul_le_mul_of_nonneg_right hC' (show 0 ≤ Real.exp 1920000*(2^52 : ℝ)*t^48 by positivity)
    calc
      _ ≤ (2*(t^24)⁻¹)*(Real.exp 1920000*(2^52 : ℝ)*t^48) := by nlinarith only [h']
      _ = (2^53 : ℝ)*Real.exp 1920000*((t^24)⁻¹*t^48) := by rw [pow_succ]; ring
      _ ≤ 1 := by rwa [he]
  have hDen (r : ℝ) (hr : 0 < r) (hrt : r ≤ t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (∫ y, kernel n r y x ∂μ) ≤ D*r^(-(3/4 : ℝ)) := by
    have h1 := measureHeat_mono hn hν hμν hr hx
    have h2 := actual_short_time_band_heat hn p pair hs hε hb hM u q hq hq₀ hu hc₀ hcc ht htU hsmall
      ⟨hr,hrt⟩ hx
    change measureHeat ν r x ≤ B*(t/r)^(3/4 : ℝ)*_ at h2
    have h3 := h2.trans (mul_le_of_le_one_right
      (mul_nonneg hB (Real.rpow_nonneg (div_nonneg ht.le hr.le) _))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    have he : B*(t/r)^(3/4 : ℝ) = D*r^(-(3/4 : ℝ)) := by
      rw [Real.div_rpow ht.le hr.le,Real.rpow_neg hr.le]
      dsimp only [D]
      ring
    rw [he] at h3
    refine (le_of_eq ?_).trans (h1.trans h3)
    exact integral_congr_ae (ae_of_all _ fun y => kernel_symm _ _ _)
  have htrace := short_heat_density_scalar_trace hn hμ hF hD (by norm_num : (3/4 : ℝ) < 1) ht hDen
  have hPower : t^(1-(3/4 : ℝ))*(t^(3/4 : ℝ)) = t := by
    rw [← Real.rpow_add ht]
    norm_num
  have heD : D*t^(1-(3/4 : ℝ)) = 48*c₀*Real.exp 1935000*s := by
    dsimp only [D,B]
    rw [hC]
    calc
      _ = 48*c₀*Real.exp 1935000*(s/t)*(t^(1-(3/4 : ℝ))*t^(3/4 : ℝ)) := by ring
      _ = _ := by rw [hPower]; field_simp [ht.ne']
  change (∫ x, F x^2 ∂μ) ≤ _
  change (∫ x, F x^2 ∂μ) ≤ _ at htrace
  refine htrace.trans_eq ?_
  rw [show (1-(3/4 : ℝ))/2=1/8 by norm_num,
    mul_assoc (2+4/(1-(2:ℝ)^(-(1/8 : ℝ)))^2) D,heD]
  change (2+4/(1-(2:ℝ)^(-(1/8 : ℝ)))^2)*(48*c₀*Real.exp 1935000*s)*_ = _
  dsimp only [c₀]
  ring

end YauGap.Moving
