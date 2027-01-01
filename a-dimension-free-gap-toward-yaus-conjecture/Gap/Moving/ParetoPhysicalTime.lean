module

public import Gap.Moving.MovingPareto
public import Gap.Moving.ActualScoreAngleBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace YauGap.Moving

/-- Change variables from the dilation law to physical heat time. -/
theorem movingPareto_physical_time {t : ℝ} (ht : 0 < t) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    movingPareto (fun z => F (z*t)) =
      ∫⁻ l in Ioi t, ENNReal.ofReal (movingHeatTimeDensity t l)*F l := by
  let k := fun l => ENNReal.ofReal (movingHeatTimeDensity t l)*F l
  have hn : Measurable (fun l : ℝ => l^97) := (continuous_id.pow 97).measurable
  have hk : Measurable k := (ENNReal.measurable_ofReal.comp (measurable_const.div hn)).mul hF
  have hm : Measurable (fun z : ℝ => z*t) := measurable_id.mul_const _
  have hpre : (fun z : ℝ => z*t) ⁻¹' Ioi t = Ioi 1 := by
    ext z
    change t < z*t ↔ 1 < z
    simpa only [one_mul] using (mul_lt_mul_iff_of_pos_right ht (b := 1) (c := z))
  rw [show (∫⁻ l in Ioi t, k l) = _ from congrArg
    (fun μ : Measure ℝ => ∫⁻ l in Ioi t, k l ∂μ) (Real.smul_map_volume_mul_right ht.ne').symm]
  rw [setLIntegral_smul_measure]
  have hset : (∫⁻ l in Ioi t, k l ∂Measure.map (fun z : ℝ => z*t) volume) =
      ∫⁻ z in Ioi 1, k (z*t) := by
    rw [← hpre]
    exact setLIntegral_map measurableSet_Ioi hk hm
  rw [hset,abs_of_pos ht,smul_eq_mul]
  have hZ : Measurable (fun z : ℝ => k (z*t)) := hk.comp hm
  rw [← lintegral_const_mul _ hZ]
  unfold movingPareto
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with z hz
  have hz₀ := zero_lt_one.trans hz
  change ENNReal.ofReal (96/z^97)*F (z*t) =
    ENNReal.ofReal t*(ENNReal.ofReal (movingHeatTimeDensity t (z*t))*F (z*t))
  rw [← mul_assoc,← ENNReal.ofReal_mul ht.le]
  congr 2
  unfold movingHeatTimeDensity
  rw [mul_pow]
  field_simp

end YauGap.Moving
