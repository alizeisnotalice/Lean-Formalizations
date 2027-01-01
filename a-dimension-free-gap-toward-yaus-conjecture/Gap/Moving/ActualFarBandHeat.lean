module

public import Gap.Moving.ActualBandHeat

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat

/-- Retain the full short-time ratio in the Gaussian exponent above the
upper edge of a genuinely restricted moving band. -/
theorem actual_short_time_band_heat_above {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t : ℝ} (hc₀ : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    {l : ℝ} (hl : l ∈ Ioc 0 t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let B := Real.log (v t x)-Real.log (C₀*s)
    1920000 ≤ B →
    measureHeat σ l x ≤ (192*C₀*Real.exp 1935000)*(s/t)*(t/l)^(3/4 : ℝ)*
      Real.exp (-(B^2*t/(245760000*l))) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let g := Real.log ∘ v t
  let σ₀ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let S := centralBand c₀ C₀ s v t
  let σ := σ₀.restrict S
  let Chi := Real.log (C₀*s)
  let B := g x-Chi
  let L := M^4*p.upper
  let E := (24*C₀*Real.exp 1935000)*(s/t)
  have hC₀ := hc₀.trans_le hcc
  have hPupper : 0 ≤ p.upper := (p.lower_pos.le.trans (p.lower_le x hx)).trans (p.le_upper x hx)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hσL : σ₀ ≤ ENNReal.ofReal L • round n := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal L • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hσL
  have hσ₀ : ∀ᵐ y ∂σ₀, ‖y‖ = Real.sqrt n := obstacleMeasure_support p pair u b
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n := ae_restrict_of_ae hσ₀
  have hPos (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : 0 < v t y :=
    (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hy).1
  have hv := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht
    (by linarith only [ht,htU]) hx).2.2.1.continuous
  have hg : Measurable g := Real.measurable_log.comp hv.measurable
  have hdom : σ ≤ ENNReal.ofReal L • (round n).restrict {y | g y ≤ Chi} := by
    rw [← Measure.restrict_smul]
    apply Measure.restrict_mono' _ hσL
    filter_upwards [hσ₀] with y hy hyS
    exact (Real.log_le_log_iff (hPos y hy) (mul_pos hC₀ hs)).mpr hyS.2
  have hT (y : Amb n) (hy : ‖y‖ = Real.sqrt n) (r : ℝ) (hr : r ∈ Ioc 0 t) (D : ℝ)
      (hD : 2*((120000 : ℝ)/t)*r ≤ D) :
      (∫ z in {z | D < |g z-g y|}, kernel n r y z ∂round n) ≤
        2*Real.exp (-(D^2*t/(16*120000*r))) := by
    have hD' : 120000*r/t ≤ D := by
      have he : 2*((120000 : ℝ)/t)*r = 2*(120000*r/t) := by ring
      rw [he] at hD
      have hp : 0 ≤ (120000 : ℝ)*r/t := div_nonneg (mul_nonneg (by norm_num) hr.1.le) ht.le
      linarith only [hD,hp]
    have hh := actual_log_scale_displacement hn p pair hs hε hb hM u q hq hq₀ hu ht htU hr.1 hD' hy
    change (∫ z in {z | D < |g z-g y|}, kernel n r y z ∂round n) ≤ _ at hh
    simpa only [show (16 : ℝ)*120000=1920000 by norm_num,neg_div] using hh
  have hBound (r : ℝ) (hr : r ∈ Ioc 0 t) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      measureHeat σ r y ≤ E*(t/r)^(3/4 : ℝ) := by
    have h := actual_short_time_band_heat hn p pair hs hε hb hM u q hq hq₀ hu hc₀ hcc ht htU hsmall hr hy
    let sep := logBandDistance (Real.log (c₀*s)) Chi (g y)
    change measureHeat σ r y ≤ E*(t/r)^(3/4 : ℝ)*Real.exp (-(sep^2/245760000)) at h
    have hp := Real.rpow_nonneg (div_nonneg ht.le hr.1.le) (3/4 : ℝ)
    exact h.trans (mul_le_of_le_one_right (mul_nonneg hE hp)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  change 1920000 ≤ B → measureHeat σ l x ≤ _
  intro hB
  have hΛ : 8 ≤ B^2/(2048*(120000:ℝ)) := by
    have hh := pow_le_pow_left₀ (show (0:ℝ)≤1920000 by norm_num) hB 2
    norm_num at hh ⊢
    linarith only [hh]
  have h := measureHeat_normalized_exit hn hσ hg (by norm_num : (0:ℝ)<120000)
    ((show (16:ℝ)*120000=1920000 by norm_num).le.trans hB) hl.1 hl.2 hE hL hΛ
    hT hBound hdom hx (by dsimp [B]; ring_nf; exact le_rfl)
  change measureHeat σ l x ≤ (192*C₀*Real.exp 1935000)*(s/t)*(t/l)^(3/4 : ℝ)*
    Real.exp (-(B^2*t/(245760000*l)))
  rw [show (245760000:ℝ)=2048*120000 by norm_num]
  exact h.trans_eq (by dsimp only [E]; ring)

end YauGap.Moving
