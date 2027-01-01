module

public import Gap.Moving.ScaleCalculus

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

private theorem div_pow_eq_rpow_neg {x : ℝ} (hx : 0 < x) (j : ℕ) :
    (x^j)⁻¹ = x ^ (-(j : ℝ)) := by
  rw [Real.rpow_neg hx.le, Real.rpow_natCast]

/-- The ceiling has the exact time-average factor (96/(96+48)=2/3). -/
theorem scaleAverage_ceiling {s t : ℝ} (ht : 0 < t) :
    scaleAverage (scaleCeiling s) t = 2 / 3 * scaleCeiling s t := by
  have he : (∫ l in Ioi t, scaleCeiling s l / l^97) =
      s * ∫ l in Ioi t, l ^ (-145 : ℝ) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro l hl
    have hl₀ := ht.trans (mem_Ioi.mp hl)
    have hp : l ^ (-145 : ℝ) = (l^145)⁻¹ := by
      simpa using (div_pow_eq_rpow_neg hl₀ 145).symm
    change scaleCeiling s l / l^97 = s * l^(-145 : ℝ)
    rw [hp]
    unfold scaleCeiling
    rw [div_div, ← pow_add]
    rfl
  rw [scaleAverage, he, integral_Ioi_rpow_of_lt (by norm_num : (-145 : ℝ) < -1) ht]
  have hp : t ^ ((-145 : ℝ) + 1) = (t^144)⁻¹ := by
    rw [show (-145 : ℝ) + 1 = -144 by norm_num]
    simpa using (div_pow_eq_rpow_neg ht 144).symm
  rw [hp, show t^144 = t^96 * t^48 by ring]
  unfold scaleCeiling
  field_simp
  <;> ring

theorem scaleCeiling_integrable {t s : ℝ} (ht : 0 < t) :
    IntegrableOn (fun l => scaleCeiling s l / l^97) (Ioi t) := by
  have hi : IntegrableOn (fun l : ℝ => s * l ^ (-145 : ℝ)) (Ioi t) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-145 : ℝ) < -1) ht).const_mul s
  apply hi.congr_fun _ measurableSet_Ioi
  intro l hl
  have hl₀ := ht.trans (mem_Ioi.mp hl)
  have hp : l ^ (-145 : ℝ) = (l^145)⁻¹ := by
    simpa using (div_pow_eq_rpow_neg hl₀ 145).symm
  change s * l^(-145 : ℝ) = scaleCeiling s l / l^97
  simp only [hp, scaleCeiling]
  rw [div_div, ← pow_add, div_eq_mul_inv]

/-- The saturated scale stays below its averaged ceiling whenever the
unaveraged input stays below the original ceiling. -/
theorem scaleAverage_le_ceiling {m : ℝ → ℝ} {s t : ℝ} (ht : 0 < t)
    (hi : IntegrableOn (fun l => m l / l^97) (Ioi t))
    (hm : ∀ l > t, m l ≤ scaleCeiling s l) :
    scaleAverage m t ≤ (2 / 3) * scaleCeiling s t := by
  rw [← scaleAverage_ceiling ht, scaleAverage, scaleAverage]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_on hi (scaleCeiling_integrable ht) measurableSet_Ioi
  intro l hl
  have hlpos := ht.trans (mem_Ioi.mp hl)
  exact div_le_div_of_nonneg_right (hm l (mem_Ioi.mp hl)) (by positivity)

/-- If the unaveraged scale decreases no faster than the ceiling from time
`t` onward, the averaged scale retains at least two thirds of its value. -/
theorem scaleAverage_ge_two_thirds {m : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hi : IntegrableOn (fun l => m l / l^97) (Ioi t))
    (hm : ∀ l > t, scaleCeiling (t^48 * m t) l ≤ m l) :
    (2 / 3) * m t ≤ scaleAverage m t := by
  have he := scaleAverage_ceiling (s := t^48 * m t) ht
  have hs : scaleCeiling (t^48 * m t) t = m t := by
    unfold scaleCeiling
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ ht.ne')
  rw [hs] at he
  rw [← he, scaleAverage, scaleAverage]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_on (scaleCeiling_integrable ht) hi measurableSet_Ioi
  intro l hl
  have hlpos := ht.trans (mem_Ioi.mp hl)
  exact div_le_div_of_nonneg_right (hm l (mem_Ioi.mp hl)) (by positivity)

/-- Both log-time speed bounds follow from the actual average derivative and
the lower envelope. -/
theorem scaleAverage_log_speed {m : ℝ → ℝ} {a t : ℝ} (ht : 0 < t) (hat : a < t)
    (hi : IntegrableOn (fun l => m l / l^97) (Ioi a)) (hm : ContinuousAt m t)
    (hm₀ : 0 ≤ m t) (hv : 0 < scaleAverage m t)
    (henvelope : ∀ l > t, scaleCeiling (t^48 * m t) l ≤ m l) :
    -48 ≤ t * deriv (fun l => Real.log (scaleAverage m l)) t ∧
      t * deriv (fun l => Real.log (scaleAverage m l)) t ≤ 96 := by
  have hD := hasDerivAt_scaleAverage ht hat hi hm
  have hDlog := (hD.log hv.ne').deriv
  have hlow := scaleAverage_ge_two_thirds ht (hi.mono_set (Ioi_subset_Ioi hat.le)) henvelope
  have he : t * (96 * (scaleAverage m t - m t) / t / scaleAverage m t) =
      96 * (scaleAverage m t - m t) / scaleAverage m t := by field_simp
  rw [hDlog, he]
  constructor
  · rw [le_div_iff₀ hv]
    linarith
  · rw [div_le_iff₀ hv]
    linarith

/-- Quantitative reserve between unaveraged growth (3/8) and averaged
growth (1/4), with integration only over the first doubling of heat time. -/
theorem doubling_growth_margin :
    96 / (96 - (1 / 4 : ℝ)) ≤ 96 * ∫ z in (1 : ℝ)..2, z ^ (-773 / 8 : ℝ) := by
  rw [integral_rpow (Or.inr ⟨by norm_num, by norm_num [uIcc_of_le one_le_two]⟩)]
  have he : (2 : ℝ) ^ (-765 / 8 : ℝ) ≤ 1 / 1024 := by
    calc
      _ ≤ (2 : ℝ) ^ (-10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num [Real.rpow_neg, show (10 : ℝ) = (10 : ℕ) from rfl, Real.rpow_natCast]
  norm_num only [show (-773 / 8 : ℝ) + 1 = -765 / 8 by norm_num, Real.one_rpow]
  linarith only [he]

/-- Lower growth of the averaged scale on a band where the first doubling
of the unaveraged scale remains active. -/
theorem scaleAverage_active_growth {m : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hm₀ : 0 ≤ m t)
    (hpos : ∀ l > t, 0 ≤ m l)
    (hi : IntegrableOn (fun z : ℝ => 96 * m (z * t) / z^97) (Ioi 1))
    (hactive : ∀ z ∈ Ioc (1 : ℝ) 2, z ^ (3 / 8 : ℝ) * m t ≤ m (z * t)) :
    96 / (96 - (1 / 4 : ℝ)) * m t ≤ scaleAverage m t := by
  rw [scaleAverage_changeVariables m ht]
  let G : ℝ → ℝ := fun z => (96 * m t) * z ^ (-773 / 8 : ℝ)
  have hG : IntegrableOn G (Ioc (1 : ℝ) 2) := by
    have hc : ContinuousOn G (Icc (1 : ℝ) 2) := by
      apply ContinuousOn.const_mul
      exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)))
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hcmp : (∫ z in Ioc (1 : ℝ) 2, G z) ≤
      ∫ z in Ioc (1 : ℝ) 2, 96 * m (z * t) / z^97 := by
    apply setIntegral_mono_on hG (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    intro z hz
    have hz₀ : 0 < z := zero_lt_one.trans hz.1
    have hpower : z ^ (-773 / 8 : ℝ) = (z ^ (3 / 8 : ℝ)) / z^97 := by
      rw [show (-773 / 8 : ℝ) = 3 / 8 - 97 by norm_num, Real.rpow_sub hz₀]
      congr 1
      simpa using Real.rpow_natCast z 97
    change (96 * m t) * z ^ (-773 / 8 : ℝ) ≤ _
    rw [hpower]
    have hh := mul_le_mul_of_nonneg_left (hactive z hz) (show (0 : ℝ) ≤ 96 by norm_num)
    exact (show (96 * m t) * (z ^ (3 / 8 : ℝ) / z ^ 97) =
      96 * (z ^ (3 / 8 : ℝ) * m t) / z ^ 97 by ring).le.trans
        (div_le_div_of_nonneg_right hh (by positivity))
  have hpos' : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun z : ℝ => 96 * m (z * t) / z^97 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz₀ : 0 < z := zero_lt_one.trans (mem_Ioi.mp hz)
    have hzt : t < z * t := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (mem_Ioi.mp hz) ht
    exact div_nonneg (mul_nonneg (by norm_num) (hpos _ hzt)) (by positivity)
  have hsub := setIntegral_mono_set hi hpos'
    (Eventually.of_forall (Ioc_subset_Ioi_self (a := (2 : ℝ)) (b := 1)))
  have hmargin := mul_le_mul_of_nonneg_right doubling_growth_margin hm₀
  refine hmargin.trans ?_
  calc
    _ = ∫ z in Ioc (1 : ℝ) 2, G z := by
      simp only [G, integral_const_mul, intervalIntegral.integral_of_le one_le_two]
      ring
    _ ≤ _ := hcmp.trans hsub

end YauGap.Moving
