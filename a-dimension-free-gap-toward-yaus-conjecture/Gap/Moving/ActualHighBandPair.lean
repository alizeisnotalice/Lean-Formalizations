module

public import Gap.Moving.ActualFarBandHeat
public import Gap.Moving.BandHeatPair
public import Gap.Moving.HighBandPowers
public import Gap.Moving.ActualBandEnvelope

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace YauGap.Moving

/-- High-band form of (W:21), with arbitrary powers of the moving time
and explicit extra time-ratio decay at the zero heat-time endpoint. -/
theorem actual_high_band_heat_source_mass {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t l : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (hl : 0 < l)
    (htU : 2*t ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hlCut : l ≤ cutoffTime t) (hCut : 2*cutoffTime t ≤ ε^2/32) (N : ℕ)
    (hN : (10^9 : ℝ)*((N:ℝ)+1) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {ν : Measure (Amb n)} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    (∀ᵐ x ∂ν, (t^18)⁻¹ ≤ v t x/s) →
    let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    (∫ x, measureHeat ν l x ∂σ) ≤ K*(s/t)*t^N*
      (if l ≤ t then (t/l)^(3/4 : ℝ)*(l/t)^2 else 1)*(ν univ).toReal := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let J := 192*C₀*Real.exp 1935000
  let H := bandHeatConstant C₀
  let K := J+H
  have hC := hc.trans_le hcc
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hH : 0 ≤ H := by dsimp only [H,bandHeatConstant]; positivity
  have hKJ : J ≤ K := le_add_of_nonneg_right hH
  have hKH : H ≤ K := le_add_of_nonneg_left hJ
  have hσL := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hσL
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n := ae_restrict_of_ae (obstacleMeasure_support p pair u b)
  change (∀ᵐ x ∂ν, (t^18)⁻¹ ≤ v t x/s) →
    (∫ x, measureHeat ν l x ∂σ) ≤ K*(s/t)*t^N*(if l ≤ t then (t/l)^(3/4:ℝ)*(l/t)^2 else 1)*(ν univ).toReal
  intro hHigh
  apply integral_measureHeat_le_of_density hn hσ hν hl
  filter_upwards [hν,hHigh] with x hx hHigh
  let B := Real.log (v t x)-Real.log (C₀*s)
  have hB : 15*(-Real.log t) ≤ B := by
    have hh := high_band_log_gap hs ht hC hHigh
    change _ ≤ B at hh
    linarith only [hh,hLog]
  have hHuge : 1920000 ≤ B := by
    have hNc : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
    linarith only [hN,hB,hNc]
  change measureHeat σ l x ≤ _
  by_cases hlt : l ≤ t
  · have hh := actual_short_time_band_heat_above hn p pair hs hε hb hM u q hq hq₀ hu hc hcc ht htU
      hsmall ⟨hl,hlt⟩ hx hHuge
    change measureHeat σ l x ≤ J*(s/t)*(t/l)^(3/4:ℝ)*Real.exp (-(B^2*t/(245760000*l))) at hh
    rw [ite_eq_left hlt]
    have hE := short_high_band_power ht hl hlt hN hB
    have hP : 0 ≤ (t/l)^(3/4:ℝ) := Real.rpow_nonneg (div_nonneg ht.le hl.le) _
    calc
      _ ≤ _ := hh
      _ ≤ J*(s/t)*(t/l)^(3/4:ℝ)*(t^N*(l/t)^2) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = J*((s/t)*t^N*((t/l)^(3/4:ℝ)*(l/t)^2)) := by ring
      _ ≤ K*((s/t)*t^N*((t/l)^(3/4:ℝ)*(l/t)^2)) := mul_le_mul_of_nonneg_right hKJ (by positivity)
      _ = _ := by ring
  · have hlU : 2*l ≤ ε^2/32 := by linarith only [hlCut,hCut]
    have hh := actual_long_time_band_heat hn p pair hs hε hb hM u q hq hq₀ hu hc hcc ht
      (le_of_not_ge hlt) hlU hsmall hx
    let D := logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s)) (Real.log (v t x))
    change measureHeat σ l x ≤ H*(s/t)*Real.exp (-(max 0 (D-144*Real.log (l/t))^2/983040000)) at hh
    have hDB : B ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    have hH' := middle_high_band_power ht hl hlCut hN (hB.trans hDB)
    rw [ite_eq_right hlt,mul_one]
    calc
      _ ≤ _ := hh
      _ ≤ H*(s/t)*t^N := mul_le_mul_of_nonneg_left hH' (by positivity)
      _ ≤ K*(s/t)*t^N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKH (by positivity)) (by positivity)

end YauGap.Moving
