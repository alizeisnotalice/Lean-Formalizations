module

public import Gap.Moving.ParetoPrimitive

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving

/-- Exact Pareto-to-primitive Fubini for a signed source and any finite
upper heat cutoff. -/
theorem movingPareto_signed_primitive {t L : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} (hf : Measurable f) (hfi : IntegrableOn f (Ioo 0 L)) :
    (∫ z in Ioi (1:ℝ), (96/z^97)*(∫ l in Ioo 0 (min (z*t) L), f l)) =
      ∫ l in Ioo 0 L, timeKernel t l*f l := by
  let P := fun z : ℝ => ENNReal.ofReal (96/z^97)
  let ν := volume.restrict (Ioi (1:ℝ))
  let μ := ν.withDensity P
  let I := Ioo (0:ℝ) L
  let E := {q : ℝ × ℝ | q.2 < q.1*t}
  let G := E.indicator (fun q => f q.2)
  have hP : Measurable P := by unfold P; fun_prop
  have hμ : μ univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,movingPareto_lintegral_Ioi zero_lt_one]
    norm_num
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  have hE : MeasurableSet E := measurableSet_lt measurable_snd (measurable_fst.mul_const _)
  have hGi : Integrable G (μ.prod (volume.restrict I)) :=
    (hfi.comp_snd μ).indicator hE
  have hLeft (z : ℝ) :
      (∫ l in I, G (z,l)) = ∫ l in Ioo 0 (min (z*t) L), f l := by
    have hJ : Iio (z*t) ∩ I = Ioo 0 (min (z*t) L) := by
      unfold I
      ext l
      simp only [mem_inter_iff,mem_Ioo,mem_Iio,lt_min_iff]
      tauto
    have he : (fun l => G (z,l)) = (Iio (z*t)).indicator f := by
      funext l
      have hEL : (z,l) ∈ E ↔ l ∈ Iio (z*t) := Iff.rfl
      by_cases hl : l ∈ Iio (z*t)
      · rw [show G (z,l) = E.indicator (fun q => f q.2) (z,l) from rfl,
          indicator_of_mem (hEL.mpr hl),indicator_of_mem hl]
      · rw [show G (z,l) = E.indicator (fun q => f q.2) (z,l) from rfl,
          indicator_of_notMem (fun h => hl (hEL.mp h)),indicator_of_notMem hl]
    rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,hJ]
  have hRight (l : ℝ) (hl : l ∈ I) : (∫ z, G (z,l) ∂μ) = timeKernel t l*f l := by
    let E₀ := Ioi (l/t)
    have he : (fun z => G (z,l)) = E₀.indicator (fun _ => f l) := by
      funext z
      have hER : (z,l) ∈ E ↔ z ∈ E₀ := (div_lt_iff₀ ht).symm
      by_cases hz : z ∈ E₀
      · rw [show G (z,l) = E.indicator (fun q => f q.2) (z,l) from rfl,
          indicator_of_mem (hER.mpr hz),indicator_of_mem hz]
      · rw [show G (z,l) = E.indicator (fun q => f q.2) (z,l) from rfl,
          indicator_of_notMem (fun h => hz (hER.mp h)),indicator_of_notMem hz]
    have hμE : μ E₀ = ENNReal.ofReal (timeKernel t l) := by
      rw [withDensity_apply _ measurableSet_Ioi]
      change (∫⁻ z, P z ∂ν.restrict E₀) = _
      have hν : ν.restrict E₀ = volume.restrict (Ioi (max 1 (l/t))) := by
        dsimp only [ν,E₀]
        rw [Measure.restrict_restrict measurableSet_Ioi,Ioi_inter_Ioi,max_comm]
      rw [hν,movingPareto_lintegral_Ioi (zero_lt_one.trans_le (le_max_left _ _))]
      rcases le_or_gt l t with hlt|hlt
      · rw [max_eq_left ((div_le_one ht).mpr hlt),one_pow,div_one,timeKernel_eq_one hl.1 hlt]
      · rw [max_eq_right ((one_le_div ht).mpr hlt.le),timeKernel_eq_power ht.le hl.1 hlt.le,div_pow]
        field_simp
    have hk : 0 ≤ timeKernel t l := le_min zero_le_one (pow_nonneg (div_nonneg ht.le hl.1.le) _)
    rw [he,integral_indicator measurableSet_Ioi,setIntegral_const,Measure.real,hμE,
      ENNReal.toReal_ofReal hk,smul_eq_mul]
  have hSwap := integral_integral_swap (f := fun z l => G (z,l)) hGi
  have hE₁ : (∫ z, (∫ l in I, G (z,l)) ∂μ) =
      ∫ z in Ioi (1:ℝ), (96/z^97)*(∫ l in Ioo 0 (min (z*t) L), f l) := by
    rw [integral_withDensity_eq_integral_toReal_smul hP (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    change (P z).toReal • (∫ l in I, G (z,l)) = _
    rw [hLeft,ENNReal.toReal_ofReal (by have : 0 < z := zero_lt_one.trans hz; positivity),smul_eq_mul]
  rw [← hE₁,hSwap]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hRight)

end YauGap.Moving
