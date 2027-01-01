module
public import Gap.Geometry.CommonMiddleBandHeat
public import Gap.Moving.ActualHighBandPair
public import Gap.Moving.HighReceivingSimple

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric YauGap.Endpoint YauGap.Moving YauGap.Heat YauGap.Selection
open scoped ContDiff Topology ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1100000 in
theorem actual_common_high_band_heat_source_mass (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c₀ C₀ t l : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (hl : 0 < l)
    (htU : 2*t ≤ Q.U) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hlCut : l ≤ cutoffTime t) (hCut : 2*cutoffTime t ≤ Q.U) (N : ℕ)
    (hN : (10^9 : ℝ)*((N:ℝ)+1) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {ν : Measure (Amb n)} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) :
    let v := Q.scale
    let σ := (Q.law).restrict (centralBand c₀ C₀ s v t)
    (∀ᵐ x ∂ν, (t^18)⁻¹ ≤ v t x/s) →
    let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    (∫ x, measureHeat ν l x ∂σ) ≤ K*(s/t)*t^N*
      (if l ≤ t then (t/l)^(3/4 : ℝ)*(l/t)^2 else 1)*(ν univ).toReal := by
  let v := Q.scale
  let σ₀ := Q.law
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let J := 192*C₀*Real.exp 1935000
  let H := bandHeatConstant C₀
  let K := J+H
  have hC := hc.trans_le hcc
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hH : 0 ≤ H := by dsimp only [H,bandHeatConstant]; positivity
  have hKJ : J ≤ K := le_add_of_nonneg_right hH
  have hKH : H ≤ K := le_add_of_nonneg_left hJ
  let : IsFiniteMeasure σ₀ := ⟨by exact (Q.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n :=
    ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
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
  · have hh := common_short_time_band_heat_above Q hs hc hcc ht htU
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
  · have hlU : 2*l ≤ Q.U := by linarith only [hlCut,hCut]
    have hh := common_middle_time_band_heat Q hs hc hcc ht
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

end YauGap.Geometry
