module

public import Gap.Moving.ActualBandHeat
public import Gap.Moving.ActualLogTimeDrift
public import Gap.Moving.HeatBandSpread

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Heat

/-- The longer-time part of (W:8) for the true restricted obstacle measure.
The loss of logarithmic separation is exactly the sum of the two speed bounds. -/
theorem actual_long_time_band_heat {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t l : ℝ} (hc₀ : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (htl : t ≤ l)
    (hlU : 2*l ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let B := logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s)) (Real.log (v t x))
    let d := max 0 (B-144*Real.log (l/t))
    measureHeat σ l x ≤ (72*C₀*Real.exp (1935000+(480000 : ℝ)^2/983040000))*(s/t)*
      Real.exp (-(d^2/983040000)) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let g := Real.log ∘ v t
  let G := Real.log ∘ v l
  let σ₀ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let Clo := Real.log (c₀*s)
  let Chi := Real.log (C₀*s)
  let K := (24*C₀*Real.exp 1935000)*(s/t)
  let c : ℝ := 1/245760000
  let r : ℝ := 1/983040000
  let Δ := 144*Real.log (l/t)
  let d := max 0 (logBandDistance Clo Chi (g x)-Δ)
  have hC₀ := hc₀.trans_le hcc
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have htlU : 2*t ≤ ε^2/32 := (mul_le_mul_of_nonneg_left htl (by norm_num)).trans hlU
  have hFirst (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      measureHeat σ t y ≤ K*Real.exp (-(c*(logBandDistance Clo Chi (g y))^2)) := by
    have hh := actual_short_time_band_heat hn p pair hs hε hb hM u q hq hq₀ hu hc₀ hcc ht htlU
      hsmall ⟨ht,le_rfl⟩ hy
    change measureHeat σ t y ≤ K*(t/t)^(3/4 : ℝ)*Real.exp (-(logBandDistance Clo Chi (g y)^2/245760000)) at hh
    rw [div_self ht.ne',Real.one_rpow,mul_one] at hh
    have he : -(logBandDistance Clo Chi (g y)^2/245760000) = -(c*(logBandDistance Clo Chi (g y))^2) := by
      dsimp [c]
      ring
    rwa [he] at hh
  have hRout : (3*Real.exp (r*(4*(120000 : ℝ))^2))*K*Real.exp (-(r*d^2)) =
      (72*C₀*Real.exp (1935000+(480000 : ℝ)^2/983040000))*(s/t)*Real.exp (-(d^2/983040000)) := by
    have he : Real.exp (r*(4*(120000 : ℝ))^2)*Real.exp 1935000 =
        Real.exp (1935000+(480000 : ℝ)^2/983040000) := by rw [← Real.exp_add]; congr 1; dsimp [r]; ring
    dsimp only [K]
    have he' : -(r*d^2) = -(d^2/983040000) := by dsimp [r]; ring
    rw [he']
    calc
      _ = (72*C₀*(Real.exp (r*(4*(120000 : ℝ))^2)*Real.exp 1935000))*(s/t)*
          Real.exp (-(d^2/983040000)) := by ring
      _ = _ := by rw [he]
  change measureHeat σ l x ≤ (72*C₀*Real.exp (1935000+(480000 : ℝ)^2/983040000))*(s/t)*
    Real.exp (-(d^2/983040000))
  rw [← hRout]
  rcases htl.eq_or_lt with he | htl
  · subst l
    have hd : d = logBandDistance Clo Chi (g x) := by
      dsimp only [d,Δ]
      rw [div_self ht.ne',Real.log_one,mul_zero,sub_zero]
      exact max_eq_right (show 0 ≤ logBandDistance Clo Chi (g x) from le_max_left _ _)
    have hcr : r ≤ c := by norm_num [r,c]
    have hye : Real.exp (-(c*(logBandDistance Clo Chi (g x))^2)) ≤ Real.exp (-(r*d^2)) := by
      rw [hd]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcr (sq_nonneg _)))
    have hConst : 1 ≤ 3*Real.exp (r*(4*(120000 : ℝ))^2) := by
      have hh := Real.one_le_exp (show 0 ≤ r*(4*(120000 : ℝ))^2 by dsimp [r]; positivity)
      linarith only [hh]
    exact (hFirst x hx).trans ((mul_le_mul_of_nonneg_left hye hK).trans (by
      have hQ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK hConst)
        (Real.exp_nonneg (-(r*d^2)))
      exact hQ))
  · let h := l-t
    have hh : 0 < h := sub_pos.mpr htl
    have hhl : h ≤ l := sub_le_self _ ht.le
    have hσL := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
    let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
      rw [Measure.smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
      exact ENNReal.ofReal_lt_top⟩
    let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hσL
    have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n := ae_restrict_of_ae (obstacleMeasure_support p pair u b)
    have hvT := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht
      (by linarith only [ht,htlU]) hx).2.2.1.continuous
    have hvL := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu (ht.trans htl)
      (by linarith only [ht,htl,hlU]) hx).2.2.1.continuous
    have hg : Measurable g := Real.measurable_log.comp hvT.measurable
    have hG : Measurable G := Real.measurable_log.comp hvL.measurable
    have hI := measureHeat_integrable_transition hn hσ ht hh hx
    have hDrift (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : |(g y-g x)-(G y-G x)| ≤ Δ := by
      have hx' := actual_log_scale_time_drift hn p pair hs hε hb hM u q hq hq₀ hu ht htl.le hlU hx
      have hy' := actual_log_scale_time_drift hn p pair hs hε hb hM u q hq hq₀ hu ht htl.le hlU hy
      change _ ≤ G x-g x ∧ G x-g x ≤ _ at hx'
      change _ ≤ G y-g y ∧ G y-g y ≤ _ at hy'
      dsimp only [Δ]
      rw [abs_le']
      exact ⟨by linarith only [hx'.2,hy'.1],by linarith only [hx'.1,hy'.2]⟩
    have hT (B : ℝ) (hB : 2*((120000 : ℝ)/l)*h ≤ B) :
        (∫ y in {y | B < |G y-G x|}, kernel n h x y ∂round n) ≤
          2*Real.exp (-(B^2*l/(16*120000*h))) := by
      have hpos : 0 ≤ (120000 : ℝ)*h/l := div_nonneg (mul_nonneg (by norm_num) hh.le) (ht.trans htl).le
      have hB' : 120000*h/l ≤ B := by
        have hEq : 2*((120000 : ℝ)/l)*h = 2*(120000*h/l) := by ring
        rw [hEq] at hB
        linarith only [hB,hpos]
      have h := actual_log_scale_displacement hn p pair hs hε hb hM u q hq hq₀ hu (ht.trans htl) hlU hh hB' hx
      change (∫ y in {y | B < |G y-G x|}, kernel n _ x y ∂round n) ≤ _ at h
      simpa only [show (16 : ℝ)*120000=1920000 by norm_num,neg_div] using h
    have hS := round_heat_spread_band hn hg hG (c := c) (r := r)
      (by norm_num : (0 : ℝ) < 120000) hK (by norm_num [c])
      (by norm_num [r]) (by norm_num [c,r]) (by norm_num [r]) (ht.trans htl) hh hhl hx
      hI hFirst hDrift hT
    change (∫ y, measureHeat σ t y ∂roundTransition n h x) ≤
      (3*Real.exp (r*(4*(120000 : ℝ))^2))*K*Real.exp (-(r*d^2)) at hS
    rw [measureHeat_semigroup hn hσ ht hh hx,show h+t=l by dsimp [h]; ring] at hS
    exact hS

end YauGap.Moving
