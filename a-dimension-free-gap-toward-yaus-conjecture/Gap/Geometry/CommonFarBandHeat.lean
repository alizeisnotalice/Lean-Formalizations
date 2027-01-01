module
public import Gap.Endpoint.CommonRestrictedBandHeat
public import Gap.Endpoint.CommonLogDisplacement
public import Gap.Moving.ActualFarBandHeat
public import Gap.Moving.ActualBandHeatLong
public import Gap.Moving.HighBandPowers
public import Gap.Endpoint.CommonLawMassBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric YauGap.Endpoint YauGap.Moving YauGap.Heat YauGap.Selection
open scoped ContDiff Topology ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_short_time_band_heat_above (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c₀ C₀ t : ℝ} (hc₀ : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (htU : 2*t ≤ Q.U)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    {l : ℝ} (hl : l ∈ Ioc 0 t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := Q.scale
    let σ := (Q.law).restrict (centralBand c₀ C₀ s v t)
    let B := Real.log (v t x)-Real.log (C₀*s)
    1920000 ≤ B →
    measureHeat σ l x ≤ (192*C₀*Real.exp 1935000)*(s/t)*(t/l)^(3/4 : ℝ)*
      Real.exp (-(B^2*t/(245760000*l))) := by
  let v := Q.scale
  let g := Real.log ∘ v t
  let σ₀ := Q.law
  let S := centralBand c₀ C₀ s v t
  let σ := σ₀.restrict S
  let Chi := Real.log (C₀*s)
  let B := g x-Chi
  let L := (∑ i ∈ Q.indices,Q.c i*(Q.component i).M^4)*p.upper
  let E := (24*C₀*Real.exp 1935000)*(s/t)
  have hC₀ := hc₀.trans_le hcc
  have hPupper : 0 ≤ p.upper := (p.lower_pos.le.trans (p.lower_le x hx)).trans (p.le_upper x hx)
  have hMass : 0 ≤ ∑ i ∈ Q.indices,Q.c i*(Q.component i).M^4 := Finset.sum_nonneg fun i hi =>
    mul_nonneg (Q.positive i hi).le (pow_nonneg (Q.component i).M_nonneg _)
  have hL : 0 ≤ L := mul_nonneg hMass hPupper
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hσL : σ₀ ≤ ENNReal.ofReal L • round n := Q.law_bound hs.le
  let : IsFiniteMeasure (ENNReal.ofReal L • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hσL
  have hσ₀ : ∀ᵐ y ∂σ₀, ‖y‖ = Real.sqrt n := (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n := ae_restrict_of_ae hσ₀
  have hPos (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : 0 < v t y :=
    (Q.temporal hs hy ht htU).1
  have hv := (Q.spatial hs ht (by linarith only [ht,htU]) hx).2.2.1.continuous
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
    have hh := Q.log_displacement hs ht htU hr.1 hD' hy
    change (∫ z in {z | D < |g z-g y|}, kernel n r y z ∂round n) ≤ _ at hh
    simpa only [show (16 : ℝ)*120000=1920000 by norm_num,neg_div] using hh
  have hBound (r : ℝ) (hr : r ∈ Ioc 0 t) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      measureHeat σ r y ≤ E*(t/r)^(3/4 : ℝ) := by
    have h := Q.restricted_band_heat hs hc₀ hcc ht htU hsmall hr hy
    let sep := logBandDistance (Real.log (c₀*s)) Chi (g y)
    change measureHeat σ r y ≤ E*(t/r)^(51/100 : ℝ)*Real.exp (-(sep^2/245760000)) at h
    have hp := Real.rpow_nonneg (div_nonneg ht.le hr.1.le) (51/100 : ℝ)
    refine (h.trans (mul_le_of_le_one_right (mul_nonneg hE hp)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ((one_le_div hr.1).mpr hr.2) (by norm_num)) hE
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

end YauGap.Geometry
