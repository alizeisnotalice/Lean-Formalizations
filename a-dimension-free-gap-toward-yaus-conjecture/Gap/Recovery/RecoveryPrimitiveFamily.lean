module

public import Gap.Geometry.LocalCorrectedTensorMeasurable
public import Gap.Geometry.RoughHeatJointJets
public import Gap.Recovery.RecoveryCutoffBracket
public import Gap.Recovery.RecoveryBivectorBudgets

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint Moving InnerProductSpace TensorProduct
open scoped ENNReal ContDiff InnerProductSpace TensorProduct

variable {n : ℕ}

/-- A jointly measurable smooth spatial representative of the actual
physical heat primitive. The nonpositive endpoint is extended by zero. -/
def recoveryHeatPrimitive (hn : 0 < n) (F : Amb n → ℝ) (q : ℝ) : Amb n → ℝ :=
  scalarRotationPrimitive hn (max 0 q) F

theorem recoveryHeatPrimitive_smooth (hn : 0 < n) {F : Amb n → ℝ}
    (hF : ContDiff ℝ ∞ F) (q : ℝ) : ContDiff ℝ ∞ (recoveryHeatPrimitive hn F q) :=
  scalar_rotation_primitive_smooth hn (le_max_left _ _) hF

theorem recoveryHeatPrimitive_value (hn : 0 < n) {F : Amb n → ℝ} (hF : Continuous F)
    {q : ℝ} (hq : 0 < q) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    recoveryHeatPrimitive hn F q x = Endpoint.roundHeatPrimitive n q F x := by
  rw [recoveryHeatPrimitive,max_eq_right hq.le]
  exact scalar_rotation_primitive_eq hn hF hq.le hx

theorem recoveryHeatPrimitive_parameter_gradient_measurable (hn : 0 < n)
    {X : Type*} [MeasurableSpace X] {F : X → Amb n → ℝ}
    (hF : ∀ a, ContDiff ℝ ∞ (F a)) (hMeas : Measurable (Function.uncurry F))
    {q : X → ℝ} (hq : Measurable q) :
    Measurable (fun p : X × Amb n => gradS (recoveryHeatPrimitive hn (F p.1) (q p.1)) p.2) :=
  gradS_parameter_measurable (g := fun a => recoveryHeatPrimitive hn (F a) (q a))
    (scalar_rotation_primitive_measurable hn (measurable_const.max hq) (fun _ => le_max_left _ _) hMeas)
    (fun a => recoveryHeatPrimitive_smooth hn (hF a) (q a))

/-- The actual primitive increment is the literal derivative of the
positive-time scalar heat annulus. This discharges the representative
and derivative compatibility in the short-time recovery formula. -/
theorem recoveryHeatPrimitive_gradient_difference (hn : 0 < n) {F : Amb n → ℝ}
    (hF : ContDiff ℝ ∞ F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    gradS (recoveryHeatPrimitive hn F b) x-gradS (recoveryHeatPrimitive hn F a) x =
      gradS (fun y => ∫ w in a..b, heatApply (kernel n) w F y) x := by
  let G := fun t : ℝ => scalarRotationHeat hn t.toNNReal F
  have hG : ∀ t, ContDiff ℝ ∞ (G t) := fun t => scalarRotationHeat_contDiff hn t.toNNReal hF
  have hG₀ : Continuous (fun p : Amb n × ℝ => G p.2 p.1) :=
    (scalarRotationHeat_joint_continuous hn hF.continuous).comp
      continuous_swap
  have hG₁ : Continuous (fun p : Amb n × ℝ => fderiv ℝ (G p.2) p.1) :=
    (scalarRotationHeat_fderiv_joint_continuous hn hF).comp
      continuous_swap
  have hPr (q : ℝ) (hq : 0 ≤ q) :
      gradS (recoveryHeatPrimitive hn F q) x = ∫ t in 0..q, gradS (G t) x := by
    rw [recoveryHeatPrimitive,max_eq_right hq]
    change gradS (fun y => ∫ t in 0..q, G t y) x = _
    exact roundGrad_time_integral hq (fun t _ => (hG t).differentiable (by simp))
      hG₀.continuousOn hG₁.continuousOn x
  have hGrad : Continuous (fun t => gradS (G t) x) := by
    let D := fun t : ℝ => fderiv ℝ (G t) x
    let L : (Amb n →L[ℝ] ℝ) →L[ℝ] Amb n :=
      (proj x).comp (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hD : Continuous D := hG₁.comp (continuous_const.prodMk continuous_id)
    exact L.continuous.comp hD
  rw [hPr b (ha.le.trans hab),hPr a ha.le,round_annular_heat_gradient hn ha hab hF]
  have hTime := intervalIntegral.integral_add_adjacent_intervals
    (hGrad.intervalIntegrable (μ := volume) 0 a) (hGrad.intervalIntegrable (μ := volume) a b)
  rw [← hTime,add_sub_cancel_left]
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht₀ : 0 < t := ha.trans ht.1
  exact gradS_eqOn_round hn (hG t) ((heat_solves hn hF).2.1 t ht₀)
    (fun y hy => scalarRotationHeat_eq_heatApply hn ht₀ hF.continuous hy) hx

end YauGap.Recovery
