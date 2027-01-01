module

public import Gap.Moving.ActualSpatialFormula

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

/-- The averaged scale is bounded by two thirds of its actual ceiling.
This only uses the concave cutoff and the exact Pareto average. -/
theorem actual_moving_scale_le_ceiling {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) (x : Amb n) :
    movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) t x ≤
      (2/3)*scaleCeiling s t := by
  let H := actualMovingDensity hn p h hε b u q
  let U := ε^2/32
  let G := fun l y => activeSaturation s H l y/l^97
  let c := scaleCeiling s
  have hV := congrFun (actual_spatial_scale_formula hn p h (b := b) hs hε hM u q hq hu ht htU) x
  change _ = (96*t^96)*((∫ l in t..U, G l x)+(∫ l in Ioi U, c l/l^97)) at hV
  have hJ := actual_cutoff_spatial_jets hn p h (b := b) hs hε hM u q hq hu ht
  have hC : ContinuousOn (fun l => G l x) (Icc t U) := by
    let f := fun z : Amb n × ℝ => G z.2 z.1
    let k := fun l : ℝ => (x,l)
    have hmap : Continuous k := continuous_const.prodMk continuous_id
    have hc : ContinuousOn f (univ ×ˢ Icc t U) := hJ.2.1
    change ContinuousOn (f ∘ k) (Icc t U)
    exact hc.comp hmap.continuousOn (fun l hl => ⟨mem_univ _,hl⟩)
  have hI : IntervalIntegrable (fun l => G l x) volume t U := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show t ≤ U from htU)]
    exact hC
  have hIc : IntervalIntegrable (fun l => c l/l^97) volume t U :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htU).mpr
      ((scaleCeiling_integrable ht).mono_set Ioc_subset_Ioi_self)
  rw [hV,← scaleAverage_ceiling ht,
    scaleAverage_split (s := s) (m := c) (g := fun l => c l/l^97) ht htU hIc
      (fun l _ => rfl) (fun l _ => rfl)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ le_rfl
  apply intervalIntegral.integral_mono_on htU hI hIc
  intro l hl
  have hpos := ht.trans_le hl.1
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (scaleCeiling_pos hs hpos).le (heatCutoff_le_one _))
    (pow_nonneg hpos.le _)

end YauGap.Moving
