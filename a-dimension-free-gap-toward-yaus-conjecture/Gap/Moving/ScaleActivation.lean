module

public import Gap.Moving.ScaleCutoff

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

variable {α : Type*} {s U : ℝ} {density : ℝ → α → ℝ} {x : α}

theorem scaleCeiling_pos (hs : 0 < s) {l : ℝ} (hl : 0 < l) :
    0 < scaleCeiling s l := div_pos hs (pow_pos hl _)

theorem scaleCeiling_antitone (hs : 0 ≤ s) {t l : ℝ} (ht : 0 < t) (htl : t ≤ l) :
    scaleCeiling s l ≤ scaleCeiling s t :=
  div_le_div_of_nonneg_left hs (pow_pos ht _) (pow_le_pow_left₀ ht.le htl _)

private theorem saturatedScale_bounds (hs : 0 < s)
    (hpos : ∀ l > 0, 0 ≤ density l x) {l : ℝ} (hl : 0 < l) :
    0 ≤ saturatedScale s U heatCutoff density l x ∧
      saturatedScale s U heatCutoff density l x ≤ scaleCeiling s l := by
  have hceil := (scaleCeiling_pos hs hl).le
  by_cases h : l ≤ U
  · rw [saturatedScale, ite_eq_left h]
    exact ⟨mul_nonneg hceil (heatCutoff_nonneg (div_nonneg (mul_nonneg hl.le (hpos l hl)) hceil)),
      mul_le_of_le_one_right hceil (heatCutoff_le_one _)⟩
  · rw [saturatedScale, ite_eq_right h]
    exact ⟨hceil, le_rfl⟩

theorem saturatedScale_integrable (hs : 0 < s)
    (hpos : ∀ l > 0, 0 ≤ density l x)
    (hm : Measurable (fun l => density l x)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun l => saturatedScale s U heatCutoff density l x / l^97) (Ioi t) := by
  have hcut : Continuous heatCutoff :=
    continuous_iff_continuousAt.mpr fun l => (hasDerivAt_heatCutoff l).continuousAt
  have hceiling : Measurable (scaleCeiling s) := measurable_const.div (measurable_id.pow_const _)
  have hm' : Measurable (fun l => saturatedScale s U heatCutoff density l x) := by
    refine Measurable.ite measurableSet_Iic ?_ hceiling
    exact hceiling.mul (hcut.measurable.comp ((measurable_id.mul hm).div hceiling))
  apply (scaleCeiling_integrable (s := s) ht).mono' (hm'.div (measurable_id.pow_const _)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
  have hlpos := ht.trans (mem_Ioi.mp hl)
  have h := saturatedScale_bounds (U := U) hs hpos hlpos
  change ‖saturatedScale s U heatCutoff density l x / l^97‖ ≤ scaleCeiling s l / l^97
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h.1 (by positivity))]
  exact div_le_div_of_nonneg_right h.2 (by positivity)

private theorem saturated_envelope (hs : 0 < s)
    (hpos : ∀ l > 0, 0 ≤ density l x) {t : ℝ} (ht : 0 < t) (htU : t ≤ U)
    (hmono : ∀ l ∈ Icc t U, t * density t x ≤ l * density l x) (l : ℝ) (hlt : t < l) :
    scaleCeiling (t^48 * saturatedScale s U heatCutoff density t x) l ≤
      saturatedScale s U heatCutoff density l x := by
  let m := fun l => saturatedScale s U heatCutoff density l x
  let c := scaleCeiling s
  have hl := ht.trans hlt
  have hct := scaleCeiling_pos hs ht
  have hcl := scaleCeiling_pos hs hl
  have hratio :
      scaleCeiling (t^48 * m t) l = c l * (m t / c t) := by
    unfold c scaleCeiling
    field_simp
  have hmt : m t / c t = heatCutoff (t * density t x / c t) := by
    change saturatedScale s U heatCutoff density t x / scaleCeiling s t = _
    rw [saturatedScale, ite_eq_left htU, mul_comm, mul_div_cancel_right₀ _ hct.ne']
  change scaleCeiling (t^48 * m t) l ≤ m l
  rw [hratio, hmt]
  by_cases h : l ≤ U
  · change _ ≤ saturatedScale s U heatCutoff density l x
    rw [saturatedScale, ite_eq_left h]
    apply mul_le_mul_of_nonneg_left _ hcl.le
    apply heatCutoff_monotone
    calc
      t * density t x / c t ≤ t * density t x / c l :=
        div_le_div_of_nonneg_left (mul_nonneg ht.le (hpos t ht)) hcl (scaleCeiling_antitone hs.le ht hlt.le)
      _ ≤ l * density l x / c l := div_le_div_of_nonneg_right (hmono l ⟨hlt.le, h⟩) hcl.le
  · change _ ≤ saturatedScale s U heatCutoff density l x
    rw [saturatedScale, ite_eq_right h]
    exact mul_le_of_le_one_right hcl.le (heatCutoff_le_one _)

private theorem saturatedScale_continuousAt (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : t < U)
    (hc : ContinuousAt (fun l => density l x) t) :
    ContinuousAt (fun l => saturatedScale s U heatCutoff density l x) t := by
    have hceil : ContinuousAt (scaleCeiling s) t := continuousAt_const.div (continuousAt_id.pow _)
      (pow_ne_zero _ ht.ne')
    have hCont : ContinuousAt (fun l => scaleCeiling s l * heatCutoff
        (l * density l x / scaleCeiling s l)) t :=
      hceil.mul ((hasDerivAt_heatCutoff _).continuousAt.comp
        ((continuousAt_id.mul hc).div hceil (scaleCeiling_pos hs ht).ne'))
    apply hCont.congr
    filter_upwards [Iio_mem_nhds htU] with l hl
    simp [saturatedScale, ite_eq_left (mem_Iio.mp hl).le]

theorem movingScale_pos_of_raw (hs : 0 < s) (hpos : ∀ l > 0, 0 ≤ density l x)
    (hm : Measurable (fun l => density l x)) {t : ℝ} (ht : 0 < t) (htU : t ≤ U)
    (hmono : ∀ l ∈ Icc t U, t * density t x ≤ l * density l x)
    (hraw : 0 < density t x) : 0 < movingScale s U heatCutoff density t x := by
  have hlo := scaleAverage_ge_two_thirds ht (saturatedScale_integrable (U := U) hs hpos hm ht)
    (saturated_envelope hs hpos ht htU hmono)
  have hceil := scaleCeiling_pos hs ht
  have hr : 0 < t * density t x / scaleCeiling s t := div_pos (mul_pos ht hraw) hceil
  have hc : 0 < heatCutoff (t * density t x / scaleCeiling s t) := by
    let m := min (1/2 : ℝ) (t * density t x / scaleCeiling s t)
    have hmp : 0 < m := lt_min (by norm_num) hr
    have hml : m ≤ (1/2 : ℝ) := min_le_left _ _
    exact hmp.trans_le ((heatCutoff_eq_id hmp.le hml).symm.trans_le
      (heatCutoff_monotone (min_le_right _ _)))
  have hsat : 0 < saturatedScale s U heatCutoff density t x := by
    rw [saturatedScale, ite_eq_left htU]
    exact mul_pos hceil hc
  exact (mul_pos (by norm_num : (0 : ℝ) < 2/3) hsat).trans_le hlo

/-- The unsaturated raw mass is controlled by its own averaged scale. -/
theorem movingScale_raw_le_of_small_ceiling (hs : 0 < s)
    (hpos : ∀ l > 0, 0 ≤ density l x) (hm : Measurable (fun l => density l x))
    {t : ℝ} (ht : 0 < t) (htU : t ≤ U)
    (hmono : ∀ l ∈ Icc t U, t * density t x ≤ l * density l x)
    (hsmall : movingScale s U heatCutoff density t x ≤ scaleCeiling s t / (2^52 : ℝ)) :
    t*density t x ≤ (3/2) * movingScale s U heatCutoff density t x := by
  let m := fun l => saturatedScale s U heatCutoff density l x
  let c := scaleCeiling s t
  let w := t*density t x
  have hc : 0 < c := scaleCeiling_pos hs ht
  have hlo := scaleAverage_ge_two_thirds ht (saturatedScale_integrable (U := U) hs hpos hm ht)
    (saturated_envelope hs hpos ht htU hmono)
  change (2/3)*m t ≤ movingScale s U heatCutoff density t x at hlo
  have hmt : m t = c * heatCutoff (w/c) := by
    exact ite_eq_left htU
  have hu : w/c ≤ 1/2 := by
    by_contra! hbig
    have hcut : (1/2 : ℝ) ≤ heatCutoff (w/c) := by
      rw [← heatCutoff_eq_id (by norm_num : (0 : ℝ) ≤ 1/2) le_rfl]
      exact heatCutoff_monotone hbig.le
    have hmul := mul_le_mul_of_nonneg_left hcut hc.le
    rw [← hmt] at hmul
    change movingScale s U heatCutoff density t x ≤ c/(2^52 : ℝ) at hsmall
    norm_num at hsmall
    linarith only [hlo,hmul,hsmall,hc]
  rw [heatCutoff_eq_id (div_nonneg (mul_nonneg ht.le (hpos t ht)) hc.le) hu,
    mul_div_cancel₀ _ hc.ne'] at hmt
  rw [hmt] at hlo
  linarith only [hlo]

/-- Temporal part of the scale bounds on the actual capped average. -/
theorem movingScale_log_speed (hs : 0 < s) (hpos : ∀ l > 0, 0 ≤ density l x)
    (hm : Measurable (fun l => density l x)) {t : ℝ} (ht : 0 < t) (htU : t < U)
    (hc : ContinuousAt (fun l => density l x) t)
    (hmono : ∀ l ∈ Icc t U, t * density t x ≤ l * density l x)
    (hv : 0 < movingScale s U heatCutoff density t x) :
    -48 ≤ t * deriv (fun l => Real.log (movingScale s U heatCutoff density l x)) t ∧
      t * deriv (fun l => Real.log (movingScale s U heatCutoff density l x)) t ≤ 96 := by
  exact scaleAverage_log_speed ht (half_lt_self ht)
    (saturatedScale_integrable (U := U) hs hpos hm (half_pos ht)) (saturatedScale_continuousAt hs ht htU hc)
    (saturatedScale_bounds (U := U) hs hpos ht).1 hv
    (saturated_envelope hs hpos ht htU.le hmono)

/-- At a small fraction of the ceiling the averaged time speed is at least
(1/4), using only (3/8) growth at the first doubling of the raw heat scale. -/
theorem movingScale_active_log_speed (hs : 0 < s) (hpos : ∀ l > 0, 0 ≤ density l x)
    (hm : Measurable (fun l => density l x)) {t : ℝ} (ht : 0 < t) (htU : 2 * t ≤ U)
    (hc : ContinuousAt (fun l => density l x) t)
    (hmono : ∀ l ∈ Icc t U, t * density t x ≤ l * density l x)
    (hgrowth : ∀ z ∈ Ioc (1 : ℝ) 2,
      z ^ (3 / 8 : ℝ) * (t * density t x) ≤ (z * t) * density (z * t) x)
    (hv : 0 < movingScale s U heatCutoff density t x)
    (hsmall : movingScale s U heatCutoff density t x ≤ scaleCeiling s t / (2^52 : ℝ)) :
    1 / 4 ≤ t * deriv (fun l => Real.log (movingScale s U heatCutoff density l x)) t := by
  let m := fun l => saturatedScale s U heatCutoff density l x
  let c := scaleCeiling s
  let w := fun l => l * density l x
  have htU' : t < U := by linarith
  have hct := scaleCeiling_pos hs ht
  have hwt : 0 ≤ w t := mul_nonneg ht.le (hpos t ht)
  have hmt : 0 ≤ m t := (saturatedScale_bounds (U := U) hs hpos ht).1
  have hi := saturatedScale_integrable (U := U) hs hpos hm ht
  have hlo := scaleAverage_ge_two_thirds ht hi (saturated_envelope hs hpos ht htU'.le hmono)
  have hmSmall : m t ≤ c t / (2^51 : ℝ) := by
    change scaleAverage m t ≤ c t / (2^52 : ℝ) at hsmall
    norm_num at hsmall ⊢
    linarith only [hlo, hsmall, hct.le]
  have hmt_eq : m t = c t * heatCutoff (w t / c t) := by
    change saturatedScale s U heatCutoff density t x = _
    rw [saturatedScale, ite_eq_left htU'.le]
  have hwUncap : w t / c t ≤ 1 / 2 := by
    by_contra! h
    have hhalf : (1/2 : ℝ) ≤ heatCutoff (w t / c t) := by
      rw [← heatCutoff_eq_id (by norm_num : (0 : ℝ) ≤ 1/2) le_rfl]
      exact heatCutoff_monotone h.le
    have he := mul_le_mul_of_nonneg_left hhalf hct.le
    rw [← hmt_eq] at he
    norm_num at hmSmall
    linarith only [he, hmSmall, hct]
  have hmtw : m t = w t := by
    rw [hmt_eq, heatCutoff_eq_id (div_nonneg hwt hct.le) hwUncap,
      ← mul_div_assoc, mul_div_cancel_left₀ _ hct.ne']
  have hact : ∀ z ∈ Ioc (1 : ℝ) 2, z ^ (3 / 8 : ℝ) * m t ≤ m (z * t) := by
    intro z hz
    have hz₀ := zero_lt_one.trans hz.1
    have hzT : 0 < z * t := mul_pos hz₀ ht
    have hztU : z * t ≤ U := (mul_le_mul_of_nonneg_right hz.2 ht.le).trans htU
    have hcz := scaleCeiling_pos hs hzT
    have hsmallZ : z ^ (3 / 8 : ℝ) * m t ≤ c (z * t) / 2 := by
      have hpow : z ^ (3 / 8 : ℝ) ≤ 2 :=
        (Real.rpow_le_self_of_one_le hz.1.le (by norm_num)).trans hz.2
      have hceiling : c t ≤ (2^48 : ℝ) * c (z * t) := by
        have he : c t = z^48 * c (z * t) := by
          unfold c scaleCeiling
          rw [mul_pow]
          field_simp
        rw [he]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz₀.le hz.2 _) hcz.le
      have hw := (mul_le_mul_of_nonneg_right hpow hmt).trans
        (mul_le_mul_of_nonneg_left hmSmall (by norm_num : (0 : ℝ) ≤ 2))
      norm_num at hw hceiling
      linarith only [hw, hceiling, hcz.le]
    have htest : heatCutoff (z ^ (3 / 8 : ℝ) * m t / c (z*t)) =
        z ^ (3 / 8 : ℝ) * m t / c (z*t) :=
      heatCutoff_eq_id (div_nonneg (mul_nonneg (Real.rpow_nonneg hz₀.le _) hmt) hcz.le)
        ((div_le_iff₀ hcz).mpr (by linarith only [hsmallZ]))
    have hw : z ^ (3 / 8 : ℝ) * m t ≤ w (z * t) := hmtw.symm ▸ hgrowth z hz
    have hcut := heatCutoff_monotone (div_le_div_of_nonneg_right hw hcz.le)
    have he := mul_le_mul_of_nonneg_left hcut hcz.le
    rw [htest, ← mul_div_assoc, mul_div_cancel_left₀ _ hcz.ne'] at he
    change _ ≤ saturatedScale s U heatCutoff density (z * t) x
    rw [saturatedScale, ite_eq_left hztU]
    exact he
  have hi' : IntegrableOn (fun z : ℝ => 96 * m (z*t) / z^97) (Ioi 1) := by
    let F := fun l => m l / l^97
    have he : IntegrableOn (fun z => F (z*t)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_comp_mul_right_iff F 1 ht).mpr (by simpa only [one_mul] using hi)
    have hscaled : IntegrableOn (fun z => (96*t^97) * F (z*t)) (Ioi (1 : ℝ)) := he.const_mul _
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro z hz
    have hz₀ : z ≠ 0 := ne_of_gt (zero_lt_one.trans (mem_Ioi.mp hz))
    change (96 * t^97) * (m (z*t) / (z*t)^97) = 96 * m (z*t) / z^97
    rw [mul_pow]
    field_simp
  have hp := scaleAverage_active_growth ht hmt
    (fun l hl => (saturatedScale_bounds (U := U) hs hpos (ht.trans hl)).1) hi' hact
  have hD := hasDerivAt_scaleAverage ht (half_lt_self ht)
    (saturatedScale_integrable (U := U) hs hpos hm (half_pos ht))
    (saturatedScale_continuousAt hs ht htU' hc)
  change 0 < scaleAverage m t at hv
  change 1 / 4 ≤ t * deriv (fun l => Real.log (scaleAverage m l)) t
  rw [(hD.log hv.ne').deriv]
  have he : t * (96 * (scaleAverage m t - m t) / t / scaleAverage m t) =
      96 * (scaleAverage m t - m t) / scaleAverage m t := by field_simp
  rw [he, le_div_iff₀ hv]
  norm_num at hp
  linarith only [hp]

end YauGap.Moving
