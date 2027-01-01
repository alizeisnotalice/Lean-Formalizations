module

public import Gap.Endpoint.CommonRestrictedBandHeat
public import Gap.Endpoint.CommonLawMassBudget

/-! # A common spherical density bound at all actual heat times -/

@[expose] public noncomputable section

open MeasureTheory Set Filter YauGap.Endpoint YauGap.Moving YauGap.Heat
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_band_heat_uniform (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C t l : ℝ} (hc : 0 < c) (hcc : c ≤ C) (ht : 0 < t) (hl : 0 < l) (htU : 2*t ≤ Q.U)
    (hSmall : C*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let σ := Q.law.restrict (centralBand c C s Q.scale t)
    measureHeat σ l x ≤ (24*C*Real.exp 1935000)*(s/t)*max 1 ((t/l)^(3/4:ℝ)) := by
  let σ := Q.law.restrict (centralBand c C s Q.scale t)
  let K := (24*C*Real.exp 1935000)*(s/t)
  have hC := hc.trans_le hcc
  have hK : 0 ≤ K := by unfold K; positivity
  have hB (r : ℝ) (hr : r ∈ Ioc 0 t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      measureHeat σ r x ≤ K*(t/r)^(3/4:ℝ) := by
    have h := Q.restricted_band_heat hs hc hcc ht htU hSmall hr hx
    let d := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log (Q.scale t x))
    change measureHeat σ r x ≤ K*(t/r)^(51/100:ℝ)*Real.exp (-(d^2/245760000)) at h
    have hR : 0 ≤ (t/r)^(51/100:ℝ) := Real.rpow_nonneg (div_nonneg ht.le hr.1.le) _
    refine (h.trans (mul_le_of_le_one_right (mul_nonneg hK hR)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ((one_le_div hr.1).mpr hr.2) (by norm_num)) hK
  change measureHeat σ l x ≤ K*max 1 ((t/l)^(3/4:ℝ))
  rcases le_or_gt l t with hlt|hlt
  · exact (hB l ⟨hl,hlt⟩ x hx).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK)
  let v := l-t
  have hv : 0 < v := sub_pos.mpr hlt
  let μ := roundTransition n v x
  let : IsProbabilityMeasure μ := roundTransition_probability hn hv hx
  let : IsFiniteMeasure Q.law := ⟨by exact (Q.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n :=
    ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hA (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : measureHeat σ t y ≤ K := by
    have hh := hB t ⟨ht,le_rfl⟩ y hy
    rwa [div_self ht.ne',Real.one_rpow,mul_one] at hh
  have hI := measureHeat_integrable_transition hn hσ ht hv hx
  have hSem : (∫ y,measureHeat σ t y ∂μ) = measureHeat σ l x := by
    rw [show l = v+t by unfold v; ring]
    exact measureHeat_semigroup hn hσ ht hv hx
  have hV : (∫ y,measureHeat σ t y ∂μ) ≤ K := by
    have := integral_mono_ae hI (integrable_const K) ((roundTransition_support n v x).mono hA)
    simpa using this
  exact (hSem ▸ hV).trans (le_mul_of_one_le_right hK (le_max_left _ _))

end YauGap.Geometry
