module

public import Gap.Moving.ActualLogDisplacement
public import Gap.Moving.ObstacleHeatMeasure
public import Gap.Moving.HeatBandBootstrap

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat

/-- The short-time assertion of (W:8), with distance measured directly
on the logarithmic scale before passing to dyadic bands. -/
theorem actual_short_time_band_heat {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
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
    let B := logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s)) (Real.log (v t x))
    measureHeat σ l x ≤ (24*C₀*Real.exp 1935000)*(s/t)*(t/l)^(3/4 : ℝ)*
      Real.exp (-(B^2/245760000)) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let g := Real.log ∘ v t
  let W := obstacleWeight b (weightedH2Value p u)
  let σ₀ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let S := centralBand c₀ C₀ s v t
  let σ := σ₀.restrict S
  let Clo := Real.log (c₀*s)
  let Chi := Real.log (C₀*s)
  let L := M^4*p.upper
  let E := (3/2)*(C₀*Real.exp 1920000)*(s/t)
  have hC₀ := hc₀.trans_le hcc
  have hPupper : 0 ≤ p.upper := (p.lower_pos.le.trans (p.lower_le x hx)).trans (p.le_upper x hx)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hσL : σ₀ ≤ ENNReal.ofReal L • round n := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal L • round n) := ⟨by
    rw [Measure.smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hσL
  have hσ₀ : ∀ᵐ y ∂σ₀, ‖y‖ = Real.sqrt n := obstacleMeasure_support p pair u b
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n := ae_restrict_of_ae hσ₀
  have hPos (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : 0 < v t y :=
    (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hy).1
  have hv := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht
    (by linarith only [ht,htU]) hx).2.2.1.continuous
  have hg : Measurable g := Real.measurable_log.comp hv.measurable
  have hdomHi : σ ≤ ENNReal.ofReal L • (round n).restrict {y | g y ≤ Chi} := by
    rw [← Measure.restrict_smul]
    apply Measure.restrict_mono' _ hσL
    filter_upwards [hσ₀] with y hy hyS
    exact (Real.log_le_log_iff (hPos y hy) (mul_pos hC₀ hs)).mpr hyS.2
  have hdomLo : σ ≤ ENNReal.ofReal L • (round n).restrict {y | -g y ≤ -Clo} := by
    rw [← Measure.restrict_smul]
    apply Measure.restrict_mono' _ hσL
    filter_upwards [hσ₀] with y hy hyS
    exact neg_le_neg ((Real.log_le_log_iff (mul_pos hc₀ hs) (hPos y hy)).mpr hyS.1)
  have hT (y : Amb n) (hy : ‖y‖ = Real.sqrt n) (r : ℝ) (hr : r ∈ Ioc 0 t) (B : ℝ)
      (hB : 2*((120000 : ℝ)/t)*r ≤ B) :
      (∫ z in {z | B < |g z-g y|}, kernel n r y z ∂round n) ≤
        2*Real.exp (-(B^2*t/(16*120000*r))) := by
    have hB' : 120000*r/t ≤ B := by
      have hE : 2*((120000 : ℝ)/t)*r = 2*(120000*r/t) := by ring
      rw [hE] at hB
      have hp : 0 ≤ (120000 : ℝ)*r/t := div_nonneg (mul_nonneg (by norm_num) hr.1.le) ht.le
      linarith only [hB,hp]
    have hh := actual_log_scale_displacement hn p pair hs hε hb hM u q hq hq₀ hu ht htU hr.1 hB' hy
    change (∫ z in {z | B < |g z-g y|}, kernel n r y z ∂round n) ≤ _ at hh
    simpa only [show (16 : ℝ)*120000=1920000 by norm_num,neg_div] using hh
  have hNear (r : ℝ) (hr : r ∈ Ioc 0 t) (y : Amb n) (hy : ‖y‖ = Real.sqrt n)
      (_ : Clo-1920000 ≤ g y) (hyC : g y ≤ Chi+1920000) :
      measureHeat σ r y ≤ E*(t/r)^(3/4 : ℝ) := by
    have hvg := Real.exp_le_exp.mpr hyC
    change Real.exp (Real.log (v t y)) ≤ Real.exp (Real.log (C₀*s)+1920000) at hvg
    rw [Real.exp_log (hPos y hy),Real.exp_add,Real.exp_log (mul_pos hC₀ hs)] at hvg
    have hsmallY : v t y ≤ scaleCeiling s t/(2^52 : ℝ) := by
      unfold scaleCeiling
      apply hvg.trans
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2^52)).mpr
      apply (le_div_iff₀ (pow_pos ht 48)).mpr
      have hm := mul_le_mul_of_nonneg_right hsmall hs.le
      nlinarith only [hm]
    have hW7 := ((actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hy).2.2 hsmallY).2 r hr
    have hσle := measureHeat_mono hn hσ₀ (Measure.restrict_le_self (s := S)) hr.1 hy
    rw [measureHeat_obstacle_eq p u b r y] at hσle
    have hi : (3/2)*v t y/t ≤ E := by
      dsimp only [E]
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvg (by norm_num : (0 : ℝ) ≤ 3/2)) ht.le
      exact hh.trans_eq (by ring)
    exact (hσle.trans hW7).trans (mul_le_mul_of_nonneg_right hi
      (Real.rpow_nonneg (div_nonneg ht.le hr.1.le) _))
  have hInit (r : ℝ) (hr : r ∈ Ioc 0 t) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      measureHeat σ r y ≤ L := measureHeat_le_of_le_smul_round hn hL
    (Measure.restrict_le_self.trans hσL) hr.1 hy
  have hR : 16*(120000:ℝ) ≤ 1920000 := by norm_num
  have hΛ : 8 ≤ (1920000:ℝ)^2/(2048*120000) := by norm_num
  have hAbsorb : 8*Real.exp (-((1920000:ℝ)^2/(2048*120000))) ≤ 1/2 := by
    norm_num only [show (1920000:ℝ)^2/(2048*120000)=15000 by norm_num]
    rw [Real.exp_neg]
    have hp := Real.exp_pos (15000:ℝ)
    have h := Real.add_one_le_exp (15000:ℝ)
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    linarith only [h]
  have hBound := measureHeat_band_bootstrap hn hσ hg (by norm_num : (0 : ℝ) < 120000) hR ht
    hE hL hΛ hAbsorb hT hNear hInit hdomHi hdomLo
  have hExit := measureHeat_band_gaussian hn hσ hg (by norm_num : (0 : ℝ) < 120000) hR ht
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hE) hL hΛ hT hBound hdomHi hdomLo hl hx
  change measureHeat σ l x ≤ _
  refine hExit.trans_eq ?_
  have hExp : Real.exp (1920000:ℝ)*Real.exp ((1920000:ℝ)^2/(2048*120000)) = Real.exp 1935000 := by
    rw [← Real.exp_add]
    norm_num
  change (8*Real.exp ((1920000:ℝ)^2/(2048*120000)))*(2*E)*(t/l)^(3/4 : ℝ)*
    Real.exp (-((logBandDistance Clo Chi (g x))^2/(2048*120000))) = _
  rw [show (2048:ℝ)*120000 = 245760000 by norm_num]
  dsimp only [E]
  have he : (8*Real.exp ((1920000:ℝ)^2/(245760000)))*(2*((3/2)*(C₀*Real.exp 1920000)*(s/t))) =
      (24*C₀*Real.exp 1935000)*(s/t) := by
    calc
      _ = (24*C₀*(Real.exp 1920000*Real.exp ((1920000:ℝ)^2/(2048*120000))))*(s/t) := by ring
      _ = _ := by rw [hExp]
  rw [he]
  rfl

end YauGap.Moving
