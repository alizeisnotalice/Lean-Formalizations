module

public import Gap.Core.Comparison.Expenditure

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Moving YauGap.Comparison
open scoped ENNReal

namespace YauGap.Geometry

theorem movingPareto_fourth {C : ℝ} (hC : 0 ≤ C) :
    movingPareto (fun z => ENNReal.ofReal (C*z^4)) = ENNReal.ofReal ((96/92 : ℝ)*C) := by
  let J := Ioi (1:ℝ)
  have hI : IntegrableOn (fun z : ℝ => (96*C)*z^(-93 : ℝ)) J :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-93 : ℝ) < -1) zero_lt_one).const_mul _
  have hN : ∀ᵐ z ∂volume.restrict J, 0 ≤ (96*C)*z^(-93 : ℝ) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioi] with z hz
    exact mul_nonneg (by positivity) (Real.rpow_nonneg ((zero_lt_one.trans hz).le) _)
  unfold movingPareto
  change (∫⁻ z in J, ENNReal.ofReal (96/z^97)*ENNReal.ofReal (C*z^4)) = _
  have hE : (∫⁻ z in J, ENNReal.ofReal (96/z^97)*ENNReal.ofReal (C*z^4)) =
      ∫⁻ z in J, ENNReal.ofReal ((96*C)*z^(-93 : ℝ)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioi] with z hz
    have hz₀ := zero_lt_one.trans hz
    rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) (pow_nonneg hz₀.le _))]
    congr 1
    rw [Real.rpow_neg hz₀.le]
    have hpow : z^97=z^93*z^4 := by rw [← pow_add]
    rw [hpow]
    field_simp [hz₀.ne']
    simp only [mul_comm C]
    rw [show z^(93:ℝ) = z^(93:ℕ) by norm_cast]
  rw [hE,← ofReal_integral_eq_lintegral_ofReal hI hN,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-93 : ℝ) < -1) zero_lt_one,Real.one_rpow]
  congr 1
  ring

variable {X : Type*} [MeasurableSpace X] {σ : Measure X} [SFinite σ] {T R : ℝ}

theorem average_cost_fourth {J : ℝ × ℝ → X → ℝ≥0∞} (hJ : Measurable (Function.uncurry J))
    (hR : 0 ≤ R) (hp : ∀ᵐ x ∂σ, ∀ z > 1,
      (∫⁻ a in Iic (Real.log T), J (a,z) x) ≤ ENNReal.ofReal (R*z^4)) :
    average T (fun p => ∫⁻ x, J p x ∂σ) ≤ ENNReal.ofReal ((96/92 : ℝ)*R)*σ univ := by
  let M (p : ℝ × ℝ) := ∫⁻ x, J p x ∂σ
  have hm : Measurable M := hJ.lintegral_prod_right'
  have hh (z : ℝ) (hz : 1 < z) :
      (∫⁻ a in Iic (Real.log T), M (a,z)) ≤ ENNReal.ofReal (R*z^4)*σ univ := by
    have hq : Measurable (Function.uncurry (fun (a : ℝ) x => J (a,z) x)) :=
      hJ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    dsimp only [M]
    rw [lintegral_lintegral_swap hq.aemeasurable,← lintegral_const]
    exact lintegral_mono_ae (hp.mono fun x hx => hx z hz)
  let P (z : ℝ) := ENNReal.ofReal (96/z^97)
  have hP : Measurable P := by dsimp only [P]; fun_prop
  have hjoint : Measurable (Function.uncurry (fun a z => P z * M (a,z))) :=
    (hP.comp measurable_snd).mul hm
  change (∫⁻ a in Iic (Real.log T), ∫⁻ z in Ioi (1:ℝ), P z * M (a,z)) ≤ _
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  apply le_trans (b := movingPareto (fun z => ENNReal.ofReal (R*z^4))*σ univ)
  · unfold movingPareto
    rw [← lintegral_mul_const _ (by fun_prop)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hzM : Measurable (fun a : ℝ => M (a,z)) := hm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hzM,mul_assoc]
    exact mul_le_mul_right (hh z hz) _
  · rw [movingPareto_fourth hR]

end YauGap.Geometry
