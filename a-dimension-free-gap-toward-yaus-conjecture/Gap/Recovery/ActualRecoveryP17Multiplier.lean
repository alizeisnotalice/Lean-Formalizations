module

public import Gap.Recovery.ActualRecoveryEtaContextHeat
public import Gap.Recovery.ActualRecoveryM27CurrentCost
public import Gap.Endpoint.WeakRankThreeTrace

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Transport
open scoped ENNReal ContDiff NNReal Topology

/-- P:17 positive heat derivative budget transfers to the actual weak
cutoff gradient, without choosing a different derivative of eta. -/
theorem actual_recovery_eta_gradient_primitive {n : ℕ} (hn : 0<n)
    (w : PhysicalCutoff n) {η : Amb n→ℝ} {dη : Amb n→Amb n}
    (hη : VolumeHOne η dη) (he : w.value=ᵐ[round n] η)
    {t C : ℝ} (hHeat : ∀ x, ‖x‖=Real.sqrt n →
      positiveHeatPrimitive n t w.derivativeSource x≤ENNReal.ofReal C) :
    ∀ x, ‖x‖=Real.sqrt n → positiveHeatPrimitive n t (fun y=>‖dη y‖^2) x≤ENNReal.ofReal C := by
  have hj : VolumeHOne η w.gradient := volumeHOne_congr_ae w.weak.jet he EventuallyEq.rfl
  have hd := recovery_volumeHOne_gradient_unique hn hη hj
  intro x hx
  have hInt := hη.2.1.integrable_norm_pow (p:=2) (by norm_num)
  have hDom : (fun y=>‖dη y‖^2)≤ᵐ[round n] w.derivativeSource := by
    filter_upwards [hd] with y hy
    change ‖dη y‖^2≤|w.laplacian y|+‖w.gradient y‖^2
    rw [hy]
    exact le_add_of_nonneg_left (abs_nonneg _)
  exact (positiveHeatPrimitive_mono_source hn hx hInt w.derivativeSource_integrable hDom).trans (hHeat x hx)

/-- Original scalar multiplier P:17, with all smooth tests and the
same representative of the physical weak gradient. -/
theorem actual_recovery_eta_scalar_multiplier {n : ℕ} (hn : 0<n)
    (w : PhysicalCutoff n) {η : Amb n→ℝ} {dη : Amb n→Amb n}
    (hη : VolumeHOne η dη) (he : w.value=ᵐ[round n] η)
    {t C : ℝ} (ht : 0<t) (hC : 0≤C) (hHeat : ∀ x, ‖x‖=Real.sqrt n →
      positiveHeatPrimitive n t w.derivativeSource x≤ENNReal.ofReal C) :
    ∀ Y : Amb n→ℝ, ContDiff ℝ ∞ Y →
      (∫ x,Y x^2*‖dη x‖^2 ∂round n)≤C/(1-Real.exp (-1))*
        (∫ x,t⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n) := by
  have hP := actual_recovery_eta_gradient_primitive hn w hη he hHeat
  intro Y hY
  simp_rw [mul_comm (Y _ ^2) (‖dη _‖^2)]
  exact round_positive_trace_integrable hn (hη.2.1.integrable_norm_pow (p:=2) (by norm_num))
    (ae_of_all _ fun _=>sq_nonneg _) hY ht hC ((round_support n).mono hP)

/-- P:17 in its intrinsic tensor testing norm, including all tangent
rank-three tests (no coordinatewise dimension loss). -/
theorem actual_recovery_eta_rankThree_multiplier {n : ℕ} (hn : 0<n)
    (w : PhysicalCutoff n) {η : Amb n→ℝ} {dη : Amb n→Amb n}
    (hη : VolumeHOne η dη) (he : w.value=ᵐ[round n] η)
    {t C : ℝ} (ht : 0<t) (hC : 0≤C) (hHeat : ∀ x, ‖x‖=Real.sqrt n →
      positiveHeatPrimitive n t w.derivativeSource x≤ENNReal.ofReal C)
    {Y : Amb n→RankThree n} (hY : ContDiff ℝ ∞ Y) (hTan : TangentRankThree Y) :
    (∫ x,‖dη x‖^2*‖Y x‖^2 ∂round n)≤C/(1-Real.exp (-1))*
      (∫ x,t⁻¹*‖Y x‖^2+2*rankThreeGradientSq Y x ∂round n) := by
  apply round_gradient_multiplier_rankThree hn ht
    (div_nonneg hC (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))) hη.2.1
    (actual_recovery_eta_scalar_multiplier hn w hη he ht hC hHeat) hY hTan

end YauGap.Recovery
