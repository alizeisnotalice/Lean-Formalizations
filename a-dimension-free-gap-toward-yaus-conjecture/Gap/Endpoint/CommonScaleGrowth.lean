module

public import Gap.Moving.ActualScaleInput
public import Gap.Recovery.ScaleConstants

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving
open scoped Topology

variable {α : Type*} {s U : ℝ} {density : ℝ → α → ℝ} {x : α}

theorem common_density_rpow_mono {a b : ℝ} (ha : 0 < a) {H : ℝ → ℝ}
    (h : ∀ r ∈ Icc a b, DifferentiableAt ℝ H r ∧ -(201/400)*H r/r ≤ deriv H r) :
    MonotoneOn (fun r => r ^ (201/400 : ℝ) * H r) (Icc a b) := by
  let F := fun r => r ^ (201/400 : ℝ) * H r
  have hF (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivAt F (r ^ (201/400 : ℝ) * (deriv H r + (201/400)*H r/r)) r := by
    have hpos := ha.trans_le hr.1
    have hpow := Real.hasDerivAt_rpow_const (p := (201/400 : ℝ)) (Or.inl hpos.ne')
    have hd := hpow.mul (h r hr).1.hasDerivAt
    rw [Real.rpow_sub_one hpos.ne'] at hd
    convert hd using 1
    ring
  have hInterior : interior (Icc a b) ⊆ Icc a b := interior_subset
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun r hr => (hF r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hF r (hInterior hr)).differentiableAt.differentiableWithinAt)
  intro r hr
  rw [(hF r (hInterior hr)).deriv]
  have hp : 0 ≤ r ^ (201/400 : ℝ) := Real.rpow_nonneg (ha.trans_le (hInterior hr).1).le _
  apply mul_nonneg hp
  apply neg_le_iff_add_nonneg.mp
  simpa only [neg_mul, neg_div] using (h r (hInterior hr)).2

theorem common_density_rpow_growth {t l : ℝ} (ht : 0 < t) (htl : t ≤ l) {H : ℝ → ℝ}
    (h : ∀ r ∈ Icc t l, DifferentiableAt ℝ H r ∧ -(201/400)*H r/r ≤ deriv H r) :
    (l/t) ^ (199/400 : ℝ) * (t * H t) ≤ l * H l := by
  have hl := ht.trans_le htl
  have hmono := common_density_rpow_mono ht h (left_mem_Icc.mpr htl) (right_mem_Icc.mpr htl) htl
  have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hl.le (199/400 : ℝ))
  have hT : l^(199/400 : ℝ) * (t^(201/400 : ℝ)*H t) = (l/t)^(199/400 : ℝ)*(t*H t) := by
    rw [Real.div_rpow hl.le ht.le]
    have he : t^(201/400 : ℝ) = t/t^(199/400 : ℝ) := by
      have he := Real.rpow_sub ht (1 : ℝ) (199/400 : ℝ)
      norm_num [Real.rpow_one] at he
      exact he
    rw [he]
    field_simp
  have hL : l^(199/400 : ℝ) * (l^(201/400 : ℝ)*H l) = l*H l := by
    rw [← mul_assoc, ← Real.rpow_add hl]
    norm_num
  rwa [hT,hL] at hmul

theorem common_scaleAverage_active_growth {m : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hm₀ : 0 ≤ m t)
    (hpos : ∀ l > t, 0 ≤ m l)
    (hi : IntegrableOn (fun z : ℝ => 96 * m (z * t) / z^97) (Ioi 1))
    (hactive : ∀ z ∈ Ioc (1 : ℝ) 2, z ^ (199 / 400 : ℝ) * m t ≤ m (z * t)) :
    96 / (96 - (49 / 100 : ℝ)) * m t ≤ scaleAverage m t := by
  rw [scaleAverage_changeVariables m ht]
  let G : ℝ → ℝ := fun z => (96 * m t) * z ^ (-38601 / 400 : ℝ)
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
    have hpower : z ^ (-38601 / 400 : ℝ) = (z ^ (199 / 400 : ℝ)) / z^97 := by
      rw [show (-38601 / 400 : ℝ) = 199 / 400 - 97 by norm_num, Real.rpow_sub hz₀]
      congr 1
      simp
    change (96 * m t) * z ^ (-38601 / 400 : ℝ) ≤ _
    rw [hpower]
    have hh := mul_le_mul_of_nonneg_left (hactive z hz) (show (0 : ℝ) ≤ 96 by norm_num)
    exact (show (96 * m t) * (z ^ (199 / 400 : ℝ) / z ^ 97) =
      96 * (z ^ (199 / 400 : ℝ) * m t) / z ^ 97 by ring).le.trans
        (div_le_div_of_nonneg_right hh (by positivity))
  have hpos' : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun z : ℝ => 96 * m (z * t) / z^97 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz₀ : 0 < z := zero_lt_one.trans (mem_Ioi.mp hz)
    have hzt : t < z * t := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (mem_Ioi.mp hz) ht
    exact div_nonneg (mul_nonneg (by norm_num) (hpos _ hzt)) (by positivity)
  have hsub := setIntegral_mono_set hi hpos'
    (Eventually.of_forall (Ioc_subset_Ioi_self (a := (2 : ℝ)) (b := 1)))
  have hmargin := mul_le_mul_of_nonneg_right Recovery.commonScale_first_doubling.le hm₀
  refine hmargin.trans ?_
  calc
    _ = ∫ z in Ioc (1 : ℝ) 2, G z := by
      simp only [G, integral_const_mul, intervalIntegral.integral_of_le one_le_two]
      ring
    _ ≤ _ := hcmp.trans hsub

private theorem common_saturatedScale_bounds (hs : 0 < s)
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

theorem common_saturatedScale_continuousAt (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : t < U)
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

theorem common_movingScale_active_log_speed (hs : 0 < s) (hpos : ∀ l > 0, 0 ≤ density l x)
    (hm : Measurable (fun l => density l x)) {t : ℝ} (ht : 0 < t) (htU : 2 * t ≤ U)
    (hc : ContinuousAt (fun l => density l x) t)
    (hmono : ∀ l ∈ Icc t U, t * density t x ≤ l * density l x)
    (hgrowth : ∀ z ∈ Ioc (1 : ℝ) 2,
      z ^ (199 / 400 : ℝ) * (t * density t x) ≤ (z * t) * density (z * t) x)
    (hv : 0 < movingScale s U heatCutoff density t x)
    (hsmall : movingScale s U heatCutoff density t x ≤ scaleCeiling s t / (2^52 : ℝ)) :
    49 / 100 ≤ t * deriv (fun l => Real.log (movingScale s U heatCutoff density l x)) t := by
  let m := fun l => saturatedScale s U heatCutoff density l x
  let c := scaleCeiling s
  let w := fun l => l * density l x
  have htU' : t < U := by linarith
  have hct := scaleCeiling_pos hs ht
  have hwt : 0 ≤ w t := mul_nonneg ht.le (hpos t ht)
  have hmt : 0 ≤ m t := (common_saturatedScale_bounds (U := U) hs hpos ht).1
  have hi := saturatedScale_integrable (U := U) hs hpos hm ht
  have hraw := movingScale_raw_le_of_small_ceiling hs hpos hm ht htU'.le hmono hsmall
  have hmSmall : w t ≤ c t / (2^51 : ℝ) := by
    dsimp only [w,c]
    change _ ≤ scaleCeiling s t/(2^52 : ℝ) at hsmall
    norm_num at hsmall ⊢
    linarith only [hraw,hsmall,hct]
  have hmt_eq : m t = c t * heatCutoff (w t / c t) := by
    change saturatedScale s U heatCutoff density t x = _
    rw [saturatedScale, ite_eq_left htU'.le]
  have hwUncap : w t / c t ≤ 1 / 2 := by
    apply (div_le_iff₀ hct).mpr
    norm_num at hmSmall
    linarith only [hmSmall,hct]
  have hmtw : m t = w t := by
    rw [hmt_eq, heatCutoff_eq_id (div_nonneg hwt hct.le) hwUncap,
      ← mul_div_assoc, mul_div_cancel_left₀ _ hct.ne']
  have hact : ∀ z ∈ Ioc (1 : ℝ) 2, z ^ (199 / 400 : ℝ) * m t ≤ m (z * t) := by
    intro z hz
    have hz₀ := zero_lt_one.trans hz.1
    have hzT : 0 < z * t := mul_pos hz₀ ht
    have hztU : z * t ≤ U := (mul_le_mul_of_nonneg_right hz.2 ht.le).trans htU
    have hcz := scaleCeiling_pos hs hzT
    have hsmallZ : z ^ (199 / 400 : ℝ) * m t ≤ c (z * t) / 2 := by
      have hpow : z ^ (199 / 400 : ℝ) ≤ 2 :=
        (Real.rpow_le_self_of_one_le hz.1.le (by norm_num)).trans hz.2
      have hceiling : c t ≤ (2^48 : ℝ) * c (z * t) := by
        have he : c t = z^48 * c (z * t) := by
          unfold c scaleCeiling
          rw [mul_pow]
          field_simp
        rw [he]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz₀.le hz.2 _) hcz.le
      have hw := (mul_le_mul_of_nonneg_right hpow hmt).trans
        (mul_le_mul_of_nonneg_left (hmtw.trans_le hmSmall) (by norm_num : (0 : ℝ) ≤ 2))
      norm_num at hw hceiling
      linarith only [hw, hceiling, hcz.le]
    have htest : heatCutoff (z ^ (199 / 400 : ℝ) * m t / c (z*t)) =
        z ^ (199 / 400 : ℝ) * m t / c (z*t) :=
      heatCutoff_eq_id (div_nonneg (mul_nonneg (Real.rpow_nonneg hz₀.le _) hmt) hcz.le)
        ((div_le_iff₀ hcz).mpr (by linarith only [hsmallZ]))
    have hw : z ^ (199 / 400 : ℝ) * m t ≤ w (z * t) := hmtw.symm ▸ hgrowth z hz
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
  have hp := common_scaleAverage_active_growth ht hmt
    (fun l hl => (common_saturatedScale_bounds (U := U) hs hpos (ht.trans hl)).1) hi' hact
  have hD := hasDerivAt_scaleAverage ht (half_lt_self ht)
    (saturatedScale_integrable (U := U) hs hpos hm (half_pos ht))
    (common_saturatedScale_continuousAt hs ht htU' hc)
  change 0 < scaleAverage m t at hv
  change 49 / 100 ≤ t * deriv (fun l => Real.log (scaleAverage m l)) t
  rw [(hD.log hv.ne').deriv]
  have he : t * (96 * (scaleAverage m t - m t) / t / scaleAverage m t) =
      96 * (scaleAverage m t - m t) / scaleAverage m t := by field_simp
  rw [he, le_div_iff₀ hv]
  norm_num at hp
  linarith only [hp]

end YauGap.Endpoint
