module

public import Gap.Moving.ParetoPhysicalTime
public import Gap.Moving.PrimitiveMellin

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace YauGap.Moving

theorem movingPareto_lintegral_Ioi {c : ℝ} (hc : 0 < c) :
    (∫⁻ z in Ioi c, ENNReal.ofReal (96/z^97)) = ENNReal.ofReal (1/c^96) := by
  have hEq (z : ℝ) (hz : z ∈ Ioi c) : 96/z^97 = (96:ℝ)*z^(-(97:ℝ)) := by
    have hz₀ := hc.trans hz
    rw [Real.rpow_neg hz₀.le,show z^(97:ℝ) = z^(97:ℕ) from Real.rpow_natCast z 97,div_eq_mul_inv]
  have hi : IntegrableOn (fun z : ℝ => 96*z^(-(97:ℝ))) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(97:ℝ)) < -1) hc).const_mul 96
  have hPos : ∀ᵐ z ∂volume.restrict (Ioi c), 0 ≤ 96/z^97 :=
    (ae_restrict_mem measurableSet_Ioi).mono fun z hz => by
      have hz₀ := hc.trans hz
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hi.congr_fun (fun z hz => (hEq z hz).symm) measurableSet_Ioi) hPos,
    setIntegral_congr_fun measurableSet_Ioi hEq,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hc]
  congr 1
  rw [show (-(97:ℝ))+1 = -96 by norm_num,Real.rpow_neg hc.le,
    show c^(96:ℝ) = c^(96:ℕ) from Real.rpow_natCast c 96]
  ring

/-- The exact positive-time average for the scalar moving heat primitive. -/
theorem movingPareto_primitive {t : ℝ} (ht : 0 < t) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    movingPareto (fun z => ∫⁻ l in Ioo 0 (z*t), F l) =
      ∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (timeKernel t l)*F l := by
  let μ := volume.restrict (Ioi (1:ℝ))
  let ν := volume.restrict (Ioi (0:ℝ))
  let S := {r : ℝ × ℝ | r.2 < r.1*t}
  let P := fun z : ℝ => ENNReal.ofReal (96/z^97)
  let K := fun r : ℝ × ℝ => P r.1*F r.2
  have hP : Measurable P := by unfold P; fun_prop
  have hK : Measurable K := (hP.comp measurable_fst).mul (hF.comp measurable_snd)
  have hS : MeasurableSet S := measurableSet_lt measurable_snd (measurable_fst.mul_const _)
  have hL (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) :
      P z*(∫⁻ l in Ioo 0 (z*t), F l) = ∫⁻ l, S.indicator K (z,l) ∂ν := by
    let E := Iio (z*t)
    have he : ν.restrict E = volume.restrict (Ioo 0 (z*t)) := by
      unfold ν E
      rw [Measure.restrict_restrict measurableSet_Iio,Iio_inter_Ioi]
    rw [← he,← lintegral_indicator measurableSet_Iio,← lintegral_const_mul _ (hF.indicator measurableSet_Iio)]
    apply lintegral_congr
    intro l
    by_cases hlt : l < z*t
    · rw [indicator_of_mem (show l ∈ E from hlt),indicator_of_mem (show (z,l) ∈ S from hlt)]
    · rw [indicator_of_notMem (show l ∉ E from hlt),indicator_of_notMem (show (z,l) ∉ S from hlt),mul_zero]
  unfold movingPareto
  change (∫⁻ z, P z*(∫⁻ l in Ioo 0 (z*t), F l) ∂μ) = _
  have hSwap : (∫⁻ z, (∫⁻ l, S.indicator K (z,l) ∂ν) ∂μ) =
      ∫⁻ l, (∫⁻ z, S.indicator K (z,l) ∂μ) ∂ν :=
    lintegral_lintegral_swap (f := fun z l => S.indicator K (z,l)) (hK.indicator hS).aemeasurable
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hL),hSwap]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with l hl
  let E := Ioi (l/t)
  have hX : μ.restrict E = volume.restrict (Ioi (max 1 (l/t))) := by
    unfold μ E
    rw [Measure.restrict_restrict measurableSet_Ioi,Ioi_inter_Ioi]
    rw [max_comm]
  have he : (∫⁻ z, S.indicator K (z,l) ∂μ) =
      (∫⁻ z in Ioi (max 1 (l/t)), P z)*F l := by
    have hE : MeasurableSet E := measurableSet_Ioi
    have hmEP : Measurable (fun z => E.indicator P z) := hP.indicator hE
    rw [← hX,← lintegral_indicator hE,← lintegral_mul_const _ hmEP]
    apply lintegral_congr
    intro z
    have hr : (z,l) ∈ S ↔ z ∈ E := (div_lt_iff₀ ht).symm
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz,indicator_of_mem (hr.mpr hz)]
    · rw [indicator_of_notMem hz,indicator_of_notMem (fun h => hz (hr.mp h)),zero_mul]
  rw [he,show (∫⁻ z in Ioi (max 1 (l/t)), P z) = ENNReal.ofReal (1/(max 1 (l/t))^96) from
    movingPareto_lintegral_Ioi (zero_lt_one.trans_le (le_max_left _ _))]
  congr 2
  rcases le_or_gt l t with hlt|hlt
  · rw [max_eq_left ((div_le_one ht).mpr hlt),one_pow,div_one,timeKernel_eq_one hl hlt]
  · rw [max_eq_right ((one_le_div ht).mpr hlt.le),timeKernel_eq_power ht.le hl hlt.le,div_pow]
    field_simp

end YauGap.Moving
