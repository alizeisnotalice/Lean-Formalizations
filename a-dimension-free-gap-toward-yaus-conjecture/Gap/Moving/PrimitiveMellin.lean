module

public import Gap.Moving.HeatErrorMoments
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace YauGap.Moving

private theorem positive_time_moment {T : ℝ} (hT : 0 < T) :
    (∫⁻ r in Ioo 0 T, ENNReal.ofReal (96*r^95)) = ENNReal.ofReal (T^96) := by
  have hc : Continuous (fun r : ℝ => 96*r^95) := by fun_prop
  have hi := (hc.continuousOn.integrableOn_compact
    (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := T))).mono_set Ioo_subset_Icc_self
  have hpos : ∀ᵐ r ∂volume.restrict (Ioo 0 T), 0 ≤ 96*r^95 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun r hr => mul_nonneg (by norm_num) (pow_nonneg hr.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos,integral_const_mul,
    restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le hT.le,integral_pow]
  congr 1
  ring

/-- The exact Mellin identity behind the moving potential, including
the actual saturation tail. -/
theorem scaleAverage_primitive_lintegral {m : ℝ → ℝ} (hm : Measurable m)
    (hm₀ : ∀ l > 0, 0 ≤ m l) (hmi : ∀ r > 0, IntegrableOn (fun l => m l/l^97) (Ioi r))
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ r in Ioo 0 t, ENNReal.ofReal (scaleAverage m r/r)) =
      ∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (timeKernel t l*m l/l) := by
  let μ := volume.restrict (Ioo 0 t)
  let ν := volume.restrict (Ioi (0:ℝ))
  let P := fun r : ℝ => ENNReal.ofReal (96*r^95)
  let Q := fun l : ℝ => ENNReal.ofReal (m l/l^97)
  let f := fun r l : ℝ => if r < l then P r*Q l else 0
  have hP : Measurable P := by unfold P; fun_prop
  have hD : Continuous (fun l : ℝ => l^97) := by fun_prop
  have hQ : Measurable Q := ENNReal.measurable_ofReal.comp (hm.div hD.measurable)
  have hF : Measurable (Function.uncurry f) :=
    ((hP.comp measurable_fst).mul (hQ.comp measurable_snd)).ite
      (measurableSet_lt measurable_fst measurable_snd) measurable_const
  have h₁ : (∫⁻ r, ENNReal.ofReal (scaleAverage m r/r) ∂μ) = ∫⁻ r, (∫⁻ l, f r l ∂ν) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 t) measurableSet_Ioo] with r hr
    have hPr : 0 ≤ 96*r^95 := mul_nonneg (by norm_num) (pow_nonneg hr.1.le _)
    have hQr : ∀ᵐ l ∂volume.restrict (Ioi r), 0 ≤ m l/l^97 :=
      (ae_restrict_mem measurableSet_Ioi).mono fun l hl =>
        div_nonneg (hm₀ l (hr.1.trans hl)) (pow_nonneg (hr.1.trans hl).le _)
    have hE : scaleAverage m r/r = (96*r^95)*(∫ l in Ioi r, m l/l^97) := by
      rw [scaleAverage,show r^96 = r^95*r by ring]
      field_simp [hr.1.ne']
      <;> ring
    rw [hE,ENNReal.ofReal_mul hPr,ofReal_integral_eq_lintegral_ofReal (hmi r hr.1) hQr,
      ← lintegral_const_mul _ hQ]
    have hRestr : ν.restrict (Ioi r) = volume.restrict (Ioi r) := by
      dsimp only [ν]
      have hSub : Ioi r ⊆ Ioi (0:ℝ) := fun _ hl => hr.1.trans hl
      rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr hSub]
    rw [← hRestr,← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro l
    by_cases hl : l ∈ Ioi r
    · rw [indicator_of_mem hl]
      exact (ite_eq_left hl).symm
    · rw [indicator_of_notMem hl]
      exact (ite_eq_right hl).symm
  rw [h₁,lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with l hl
  have hX : (∫⁻ r, f r l ∂μ) = (∫⁻ r in Ioo 0 (min t l), P r)*Q l := by
    have hI : (Iio l : Set ℝ) ∩ Ioo 0 t = Ioo 0 (min t l) := by
      ext r
      simp only [mem_inter_iff,mem_Iio,mem_Ioo,lt_min_iff]
      tauto
    rw [← lintegral_mul_const _ hP,← hI]
    change _ = ∫⁻ a in Iio l ∩ Ioo 0 t, P a*Q l
    rw [← Measure.restrict_restrict measurableSet_Iio,← lintegral_indicator measurableSet_Iio]
    apply lintegral_congr
    intro r
    by_cases hr : r ∈ Iio l
    · rw [indicator_of_mem hr]
      exact ite_eq_left hr
    · rw [indicator_of_notMem hr]
      exact ite_eq_right hr
  rw [hX,show (∫⁻ r in Ioo 0 (min t l), P r) = ENNReal.ofReal ((min t l)^96) from
    positive_time_moment (lt_min ht hl)]
  change ENNReal.ofReal ((min t l)^96)*ENNReal.ofReal (m l/l^97) = _
  rw [← ENNReal.ofReal_mul (pow_nonneg (le_min ht.le hl.le) _)]
  congr 1
  rcases le_total l t with h | h
  · rw [min_eq_right h,timeKernel_eq_one hl h,one_mul,show l^97=l^96*l by ring]
    field_simp [hl.ne']
  · rw [min_eq_left h,timeKernel_eq_power ht.le hl h,div_pow,show l^97=l^96*l by ring]
    ring

end YauGap.Moving
