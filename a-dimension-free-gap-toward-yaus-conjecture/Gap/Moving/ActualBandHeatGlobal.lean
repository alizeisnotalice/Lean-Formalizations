module

public import Gap.Moving.ActualBandHeatLong

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric

namespace YauGap.Moving

open YauGap.Heat

/-- The dimension-free density bound continues by Markov contraction through
all heat times above the moving time, including beyond the cutoff. -/
theorem actual_global_time_band_heat {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t l : ℝ} (hc₀ : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (htl : t ≤ l)
    (htU : 2*t ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    measureHeat σ l x ≤ (24*C₀*Real.exp 1935000)*(s/t) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let K := (24*C₀*Real.exp 1935000)*(s/t)
  have hK : 0 ≤ K := by
    have hC : 0 < C₀ := hc₀.trans_le hcc
    dsimp only [K]
    positivity
  have hFirst (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : measureHeat σ t y ≤ K := by
    have hh := actual_short_time_band_heat hn p pair hs hε hb hM u q hq hq₀ hu hc₀ hcc ht htU
      hsmall ⟨ht,le_rfl⟩ hy
    change measureHeat σ t y ≤ K*(t/t)^(3/4 : ℝ)*Real.exp _ at hh
    rw [div_self ht.ne',Real.one_rpow,mul_one] at hh
    exact hh.trans (mul_le_of_le_one_right hK (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by norm_num)))))
  change measureHeat σ l x ≤ K
  rcases htl.eq_or_lt with he | htl
  · rw [← he]
    exact hFirst x hx
  · let h := l-t
    have hh : 0 < h := sub_pos.mpr htl
    have hσL := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
    let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
      rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
      exact ENNReal.ofReal_lt_top⟩
    let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hσL
    have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n := ae_restrict_of_ae (obstacleMeasure_support p pair u b)
    let : IsProbabilityMeasure (roundTransition n h x) := roundTransition_probability hn hh hx
    have hMon := integral_mono_ae (measureHeat_integrable_transition hn hσ ht hh hx)
      (integrable_const K) ((roundTransition_support n h x).mono fun y hy => hFirst y hy)
    rw [measureHeat_semigroup hn hσ ht hh hx,show h+t=l by dsimp [h]; ring,
      integral_const,Measure.real,MeasureTheory.measure_univ,ENNReal.toReal_one,one_smul] at hMon
    exact hMon

end YauGap.Moving
