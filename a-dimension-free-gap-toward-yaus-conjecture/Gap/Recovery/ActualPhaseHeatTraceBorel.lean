module
public import Gap.Recovery.ActualPhaseBorelRotationAdjoint
public import Gap.Recovery.BorelNormalHeat
public import Gap.Endpoint.WeakPositiveTrace
public import Gap.Endpoint.RoundHeatSmoothingBudget

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Heat Moving Selection InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff NNReal Topology
set_option maxHeartbeats 2500000
variable {n : ℕ}

theorem phase_rankThree_heat_norm_borel (hn : 0<n) {l : ℝ} (hl : 0<l)
    {Y : Amb n→RankThree n} (hY : Measurable Y)
    {M : ℝ} (_hMb : ∀ x,‖x‖=Real.sqrt n→‖Y x‖≤M)
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    ‖rankThreeRotationHeat hn l.toNNReal Y x‖≤
      heatApply (kernel n) l (fun y=>‖Y y‖) x := by
  rw [← scalarRotationHeat_eq_heatApply_borel hn hl hY.norm hx]
  unfold rankThreeRotationHeat scalarRotationHeat
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun g=>by change ‖rankThreePullback (g:End n) (Y ((g:End n) x))‖=‖Y ((g:End n) x)‖;rw [rankThreePullback_norm g]

/-- Volume heat bound from arbitrary real Borel L² input to the exact
scalar trace norm, retaining the actual positive heat source and t.
This is the required M37 volume estimate followed by M7. -/
theorem phase_scalar_borel_heat_trace (hn : 0<n) {F v : Amb n→ℝ}
    (hF : Integrable F (round n)) (hF₀ : ∀ᵐ x ∂round n,0≤F x)
    (hv : MemLp v 2 (round n)) {t l H : ℝ} (ht : 0<t) (hl : 0<l) (hH : 0≤H)
    (hHeat : ∀ᵐ x ∂round n,positiveHeatPrimitive n t F x≤ENNReal.ofReal H) :
    (∫ x,F x*(heatApply (kernel n) l v x)^2 ∂round n)≤
      (H/(1-Real.exp (-1)))*(t⁻¹+l⁻¹)*(∫ x,v x^2 ∂round n) := by
  let V := hv.toLp v
  let P := heatApply (kernel n) l v
  have hVS : P=heatApply (kernel n) l V := by
    funext x
    unfold P heatApply
    rw [if_neg hl.ne',if_neg hl.ne']
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with y hy
    rw [hy]
  have hP : ContDiff ℝ ∞ P :=
    hVS.symm ▸ roundHeatL2_smooth (Heat.actual_heat_kernel hn) hl V
  have hS := actual_roundHeat_smoothing_budget hn V hl
  dsimp only at hS
  rw [← hVS] at hS
  have hNorm : ‖V‖^2=∫ x,v x^2 ∂round n := by
    simp only [V,norm_sq_toLp,Real.norm_eq_abs,sq_abs]
  have hMass := hS.1
  have hGrad := hS.2.1
  rw [hNorm] at hMass hGrad
  have hi := round_positive_trace_integrable hn hF hF₀ hP ht hH hHeat
  have hConst : 0≤H/(1-Real.exp (-1)) := div_nonneg hH
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  have hi₁ : Integrable (fun x=>t⁻¹*P x^2) (round n) :=
    round_integrable_of_continuous (continuous_const.mul (hP.continuous.pow 2))
  have hi₂ : Integrable (fun x=>‖gradS P x‖^2) (round n) :=
    round_integrable_of_continuous ((contDiff_roundGrad hP).continuous.norm.pow 2)
  rw [integral_add hi₁ hi₂,integral_const_mul] at hi
  rw [mul_assoc]
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ hConst)
  calc
    _ ≤ t⁻¹*(∫ x,v x^2 ∂round n)+(∫ x,v x^2 ∂round n)/l :=
      add_le_add (mul_le_mul_of_nonneg_left hMass (inv_nonneg.mpr ht.le)) hGrad
    _ = _ := by rw [div_eq_mul_inv];ring

end YauGap.Recovery
