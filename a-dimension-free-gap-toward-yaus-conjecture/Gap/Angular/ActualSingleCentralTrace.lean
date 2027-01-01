module

public import Gap.Moving.ActualBandHeat
public import Gap.Recovery.CommonDensityTrace

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace YauGap.Geometry

open YauGap.Heat YauGap.Recovery YauGap.Moving

/-- The original W10 trace for the true single Bellman weight on an
enlarged positive band, with its numerical physical time threshold. -/
theorem actual_single_central_band_trace {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t c C : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) (hc : 0 < c) (hcC : c ≤ C)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1)
    {F : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
    (∫ x in centralBand c C s v t, F x^2 ∂σ) ≤
      K*C*s*(∫ x, t⁻¹*F x^2+‖gradS F x‖^2 ∂round n) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let μ := σ₀.restrict (centralBand c C s v t)
  let B := 24*C*Real.exp 1935000*(s/t)
  let D := B*t^(3/4 : ℝ)
  have hC₀ := hc.trans_le hcC
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbound := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [Measure.smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hbound
  have hσ₀ := obstacleMeasure_support p pair u b
  have hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae hσ₀
  have hDen (r : ℝ) (hr : 0 < r) (hrt : r ≤ t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (∫ y, kernel n r y x ∂μ) ≤ D*r^(-(3/4 : ℝ)) := by
    have h2 := actual_short_time_band_heat hn p pair hs hε hb hM u q hq hq₀ hu hc hcC ht htU hsmall
      ⟨hr,hrt⟩ hx
    change measureHeat μ r x ≤ B*(t/r)^(3/4 : ℝ)*_ at h2
    have h3 := h2.trans (mul_le_of_le_one_right
      (mul_nonneg hB (Real.rpow_nonneg (div_nonneg ht.le hr.le) _))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    have he : B*(t/r)^(3/4 : ℝ) = D*r^(-(3/4 : ℝ)) := by
      rw [Real.div_rpow ht.le hr.le,Real.rpow_neg hr.le]
      dsimp only [D]
      ring
    rw [he] at h3
    refine (le_of_eq ?_).trans h3
    exact integral_congr_ae (ae_of_all _ fun y => kernel_symm _ _ _)
  have htrace := short_heat_density_scalar_trace hn hμ hF hD (by norm_num : (3/4 : ℝ) < 1) ht hDen
  have hPower : t^(1-(3/4 : ℝ))*(t^(3/4 : ℝ)) = t := by
    rw [← Real.rpow_add ht]
    norm_num
  have heD : D*t^(1-(3/4 : ℝ)) = 24*C*Real.exp 1935000*s := by
    dsimp only [D,B]
    calc
      _ = 24*C*Real.exp 1935000*(s/t)*(t^(1-(3/4 : ℝ))*t^(3/4 : ℝ)) := by ring
      _ = _ := by rw [hPower]; field_simp [ht.ne']
  change (∫ x, F x^2 ∂μ) ≤ _
  change (∫ x, F x^2 ∂μ) ≤ _ at htrace
  refine htrace.trans_eq ?_
  rw [show (1-(3/4 : ℝ))/2=1/8 by norm_num,
    mul_assoc (2+4/(1-(2:ℝ)^(-(1/8 : ℝ)))^2) D,heD]
  change (2+4/(1-(2:ℝ)^(-(1/8 : ℝ)))^2)*(24*C*Real.exp 1935000*s)*_ = _
  ring

end YauGap.Geometry
