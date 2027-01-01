module

public import Gap.Moving.HeatTimeEnvelope

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving

/-- The nonnegative time average with density (96z^{-97},dz) on (z>1). -/
def movingPareto (F : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z in Ioi (1:ℝ), ENNReal.ofReal (96/z^97)*F z

/-- Squared dilations are integrable against the actual moving time law. -/
theorem movingPareto_square {C : ℝ} (hC : 0 ≤ C) :
    movingPareto (fun z => ENNReal.ofReal (C*z^2)) = ENNReal.ofReal ((96/94 : ℝ)*C) := by
  let J := Ioi (1:ℝ)
  have hI : IntegrableOn (fun z : ℝ => (96*C)*z^(-95 : ℝ)) J :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-95 : ℝ) < -1) zero_lt_one).const_mul _
  have hN : ∀ᵐ z ∂volume.restrict J, 0 ≤ (96*C)*z^(-95 : ℝ) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioi] with z hz
    exact mul_nonneg (by positivity) (Real.rpow_nonneg ((zero_lt_one.trans hz).le) _)
  unfold movingPareto
  change (∫⁻ z in J, ENNReal.ofReal (96/z^97)*ENNReal.ofReal (C*z^2)) = _
  have hE : (∫⁻ z in J, ENNReal.ofReal (96/z^97)*ENNReal.ofReal (C*z^2)) =
      ∫⁻ z in J, ENNReal.ofReal ((96*C)*z^(-95 : ℝ)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioi] with z hz
    have hz₀ := zero_lt_one.trans hz
    rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) (pow_nonneg hz₀.le _))]
    congr 1
    rw [Real.rpow_neg hz₀.le]
    have hpow : z^97=z^95*z^2 := by rw [← pow_add]
    rw [hpow]
    field_simp [hz₀.ne']
    simp only [mul_comm C]
    rw [show z^(95:ℝ) = z^(95:ℕ) by norm_cast]
  rw [hE,← ofReal_integral_eq_lintegral_ofReal hI hN,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-95 : ℝ) < -1) zero_lt_one,Real.one_rpow]
  congr 1
  ring

/-- A two-time measurable heat density gives measurable endpoint and time
primitive under the positive real dilation. -/
theorem moving_pareto_pair_measurable {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : ℝ × ℝ => ∫⁻ l in Ioo 0 (p.2*Real.exp p.1), f (Real.exp p.1,l)) ∧
    Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2*Real.exp p.1)*
      f (Real.exp p.1,p.2*Real.exp p.1)) := by
  let S := {r : (ℝ × ℝ) × ℝ | 0 < r.2 ∧ r.2 < r.1.2*Real.exp r.1.1}
  let g := fun r : (ℝ × ℝ) × ℝ => f (Real.exp r.1.1,r.2)
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (by fun_prop))
  have hg : Measurable g := hf.comp ((Real.continuous_exp.measurable.comp
    (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  constructor
  · have h := (hg.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ))
    have heq (p : ℝ × ℝ) : (∫⁻ l in Ioo 0 (p.2*Real.exp p.1), f (Real.exp p.1,l)) =
        ∫⁻ l, S.indicator g (p,l) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro l
      have he : (p,l) ∈ S ↔ l ∈ Ioo 0 (p.2*Real.exp p.1) := Iff.rfl
      by_cases hl : l ∈ Ioo 0 (p.2*Real.exp p.1)
      · rw [indicator_of_mem hl _,indicator_of_mem (he.mpr hl) _]
      · rw [indicator_of_notMem hl _,indicator_of_notMem (fun h => hl (he.mp h)) _]
    simp_rw [heq]
    exact h
  · exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (hf.comp ((Real.continuous_exp.measurable.comp measurable_fst).prodMk (by fun_prop)))

/-- Integrate a logarithmic-time estimate with a quadratic dilation envelope. -/
theorem movingPareto_lintegral_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {F : α × ℝ → ℝ≥0∞} (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ z > 1, (∫⁻ x, F (x,z) ∂μ) ≤ ENNReal.ofReal (C*z^2)) :
    (∫⁻ x, movingPareto (fun z => F (x,z)) ∂μ) ≤ ENNReal.ofReal ((96/94 : ℝ)*C) := by
  let ν := volume.restrict (Ioi (1:ℝ))
  let P := fun z : ℝ => ENNReal.ofReal (96/z^97)
  have hP : Measurable P := by dsimp only [P]; fun_prop
  have hJoint : Measurable (Function.uncurry (fun x z => P z * F (x,z))) :=
    (hP.comp measurable_snd).mul hF
  change (∫⁻ x, ∫⁻ z, P z*F (x,z) ∂ν ∂μ) ≤ _
  rw [lintegral_lintegral_swap hJoint.aemeasurable]
  calc
    _ = ∫⁻ z, P z*(∫⁻ x, F (x,z) ∂μ) ∂ν := by
      apply lintegral_congr
      intro z
      exact lintegral_const_mul _ (hF.comp (measurable_id.prodMk measurable_const))
    _ ≤ ∫⁻ z, P z*ENNReal.ofReal (C*z^2) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with z hz
      exact mul_le_mul_right (hQ z hz) _
    _ = _ := movingPareto_square hC

end YauGap.Moving
