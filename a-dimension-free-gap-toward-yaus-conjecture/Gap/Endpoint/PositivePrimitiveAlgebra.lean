module

public import Gap.Endpoint.WeakCutoffHeatAbsorption

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set Heat Selection
open scoped ENNReal

variable {n : ℕ}

theorem positiveHeatPrimitive_const (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {K : ℝ} (hK : 0 ≤ K) :
    positiveHeatPrimitive n t (fun _ => K/t) x = ENNReal.ofReal K := by
  unfold positiveHeatPrimitive
  have he : (fun r => ENNReal.ofReal (heatApply (Heat.kernel n) r (fun _ => K/t) x)) =ᵐ[volume.restrict (Ioc 0 t)]
      fun _ => ENNReal.ofReal (K/t) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 t))] with r hr
    rw [round_heat_apply_const hn hr.1.le hx]
  rw [lintegral_congr_ae he,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ← ENNReal.ofReal_mul (div_nonneg hK ht.le)]
  congr 1
  field_simp [ht.ne']

theorem positiveHeatPrimitive_add (hn : 0 < n) {t : ℝ}
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {f g : Amb n → ℝ}
    (hf : Integrable f (round n)) (hg : Integrable g (round n))
    (hf₀ : ∀ᵐ y ∂round n, 0 ≤ f y) (hg₀ : ∀ᵐ y ∂round n, 0 ≤ g y) :
    positiveHeatPrimitive n t (f+g) x = positiveHeatPrimitive n t f x + positiveHeatPrimitive n t g x := by
  unfold positiveHeatPrimitive
  have he :
      (fun r => ENNReal.ofReal (heatApply (Heat.kernel n) r (f+g) x)) =ᵐ[volume.restrict (Ioc 0 t)]
      fun r => ENNReal.ofReal (heatApply (Heat.kernel n) r f x)+ENNReal.ofReal (heatApply (Heat.kernel n) r g x) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 t))] with r hr
    have ha : heatApply (Heat.kernel n) r (f+g) x =
        heatApply (Heat.kernel n) r f x+heatApply (Heat.kernel n) r g x := by
      simp only [heatApply,ite_eq_right hr.1.ne',Pi.add_apply,mul_add]
      exact integral_add (round_heat_kernel_mul_integrable hn hr.1 x hf)
        (round_heat_kernel_mul_integrable hn hr.1 x hg)
    rw [ha,ENNReal.ofReal_add (round_heat_apply_nonnegative_ae hn hr.1 hx hf₀)
      (round_heat_apply_nonnegative_ae hn hr.1 hx hg₀)]
  rw [lintegral_congr_ae he]
  have hCont := round_heat_apply_continuousOn_pos hn hf hx
  apply lintegral_add_left'
  exact ((hCont.aemeasurable measurableSet_Ioi).mono_measure
    (Measure.restrict_mono (show Ioc 0 t ⊆ Ioi 0 from fun _ hr => hr.1) le_rfl)).ennreal_ofReal

theorem positiveHeatPrimitive_smul (n : ℕ) {t : ℝ} {x : Amb n} {c : ℝ} (hc : 0 ≤ c)
    (F : Amb n → ℝ) :
    positiveHeatPrimitive n t (c • F) x = ENNReal.ofReal c*positiveHeatPrimitive n t F x := by
  unfold positiveHeatPrimitive
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 t))] with r hr
  rw [← ENNReal.ofReal_mul hc]
  congr 1
  simp only [heatApply,ite_eq_right hr.1.ne',Pi.smul_apply,smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

end YauGap.Endpoint
