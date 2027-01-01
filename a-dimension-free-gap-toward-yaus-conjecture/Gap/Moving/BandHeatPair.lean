module

public import Gap.Moving.ActualBandHeatGlobal
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff

namespace YauGap.Moving

open YauGap.Heat

variable {n : ℕ}

/-- Exchange the receiving and source measures for the actual scalar heat. -/
theorem integral_measureHeat_swap (hn : 0 < n)
    {μ ν : Measure (Amb n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n) (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n)
    {l : ℝ} (hl : 0 < l) :
    (∫ x, measureHeat ν l x ∂μ) = ∫ y, measureHeat μ l y ∂ν := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  let F := fun r : Amb n × Amb n => kernel n l r.1 r.2
  have hC : Continuous F := by
    have he : Continuous (fun r : Amb n × Amb n => (l,coord r.1 r.2)) :=
      continuous_const.prodMk (coord_pair_smooth n).continuous
    exact continuousOn_univ.mp ((series_joint_smooth hn 0 0).continuousOn.comp he.continuousOn
      (fun _ _ => ⟨hl,mem_univ _⟩))
  have hμ' : ∀ᵐ x ∂μ, x ∈ S := hμ.mono (fun x hx => by simpa only [S,mem_sphere,dist_zero_right] using hx)
  have hν' : ∀ᵐ x ∂ν, x ∈ S := hν.mono (fun x hx => by simpa only [S,mem_sphere,dist_zero_right] using hx)
  have hI : Integrable F (μ.prod ν) := by
    have he := hC.continuousOn.integrableOn_compact (μ := μ.prod ν)
      ((isCompact_sphere (0 : Amb n) (Real.sqrt n)).prod (isCompact_sphere (0 : Amb n) (Real.sqrt n)))
    change Integrable F ((μ.prod ν).restrict (S ×ˢ S)) at he
    rwa [← Measure.prod_restrict,Measure.restrict_eq_self_of_ae_mem hμ',Measure.restrict_eq_self_of_ae_mem hν'] at he
  have h := integral_integral_swap (f := fun x y => F (x,y)) hI
  change (∫ x, measureHeat ν l x ∂μ) = _
  refine h.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  exact integral_congr_ae (ae_of_all _ fun x => kernel_symm l x y)

/-- A bound on the heat density of one source gives a bound of the same
size times the other source's mass, with no regularity of the other source. -/
theorem integral_measureHeat_le_of_density (hn : 0 < n)
    {μ ν : Measure (Amb n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n) (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n)
    {l : ℝ} (hl : 0 < l) {K : ℝ} (hK : ∀ᵐ y ∂ν, measureHeat μ l y ≤ K) :
    (∫ x, measureHeat ν l x ∂μ) ≤ K*(ν univ).toReal := by
  rw [integral_measureHeat_swap hn hμ hν hl]
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hν' : ∀ᵐ x ∂ν, x ∈ S := hν.mono (fun x hx => by simpa only [S,mem_sphere,dist_zero_right] using hx)
  have he : measureHeat μ l = YauGap.Selection.weightedHeatDensity (kernel n) μ (fun _ => 1) l := by
    funext y
    simp only [measureHeat,YauGap.Selection.weightedHeatDensity,mul_one]
  have hC := (YauGap.Selection.weightedHeatDensity_smooth hn hμ hl (contDiff_const (c := (1 : ℝ)))).continuous
  have hI : Integrable (measureHeat μ l) ν := by
    rw [he,← Measure.restrict_eq_self_of_ae_mem hν']
    exact hC.continuousOn.integrableOn_compact (isCompact_sphere _ _)
  exact (integral_mono_ae hI (integrable_const K) hK).trans_eq (by
    rw [integral_const,Measure.real,smul_eq_mul,mul_comm])


/-- The absolute mixed density estimate (W:21) for arbitrary finite
nonnegative sources and the actual central restriction of the obstacle. -/
theorem actual_band_heat_source_mass {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t l : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (hl : 0 < l)
    (htU : 2*t ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    {ν : Measure (Amb n)} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    (∫ x, measureHeat ν l x ∂σ) ≤ (24*C₀*Real.exp 1935000)*(s/t)*
      max 1 ((t/l)^(3/4 : ℝ))*(ν univ).toReal := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let K := (24*C₀*Real.exp 1935000)*(s/t)
  have hC := hc.trans_le hcc
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hσL := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hσL
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n := ae_restrict_of_ae (obstacleMeasure_support p pair u b)
  apply integral_measureHeat_le_of_density hn hσ hν hl
  filter_upwards [hν] with x hx
  change measureHeat σ l x ≤ K*max 1 ((t/l)^(3/4 : ℝ))
  by_cases hlt : l ≤ t
  · have hh := actual_short_time_band_heat hn p pair hs hε hb hM u q hq hq₀ hu hc hcc ht htU hsmall
      ⟨hl,hlt⟩ hx
    let D := logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s)) (Real.log (v t x))
    change measureHeat σ l x ≤ K*(t/l)^(3/4 : ℝ)*Real.exp (-(D^2/245760000)) at hh
    refine (hh.trans (mul_le_of_le_one_right (by positivity) ?_)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hK)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  · have hh := actual_global_time_band_heat hn p pair hs hε hb hM u q hq hq₀ hu hc hcc ht
      (le_of_not_ge hlt) htU hsmall hx
    exact hh.trans (le_mul_of_one_le_right hK (le_max_left _ _))

end YauGap.Moving
