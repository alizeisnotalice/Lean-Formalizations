module

public import Gap.Recovery.RoundPrimitiveGraphMap
public import Gap.Recovery.RoundActualHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem roundH2D_trace_ae (u : RoundDomain n) :
    roundH2D n u =ᵐ[round n]
      fun x => -LinearMap.trace ℝ (Amb n) (roundH2Hess u x).toLinearMap := by
  let T : Amb n → End n →L[ℝ] ℝ := volumeTraceFiber 1 (fun _ => 1)
  have hT := measurable_volumeTraceFiber (τ := round n) 1 (ρ := fun _ : Amb n => 1) continuous_const
  let hbound := norm_ae_bounded_round (τ := round n) (F := End n →L[ℝ] ℝ) (round_support n)
    (continuousOn_volumeTraceFiber 1 (ρ := fun _ : Amb n => 1) continuous_const (fun _ _ => zero_lt_one))
  have hAe := lpFiber_ae T hT hbound.choose hbound.choose_spec (roundH2Hess u)
  change (lpFiber T hT hbound.choose hbound.choose_spec (roundH2Hess u)) =ᵐ[round n] _
  refine hAe.mono ?_
  intro x hx
  change _ = volumeTraceFiber 1 (fun _ => 1) x (roundH2Hess u x) at hx
  rw [hx,volumeTraceFiber]
  change -(1/(1:ℝ))*LinearMap.trace ℝ (Amb n) (roundH2Hess u x).toLinearMap = _
  rw [div_one,neg_one_mul]

/-- The exact trace of the weak heat primitive for a physical L²
source, evaluated against the actual scalar kernel. -/
theorem roundPrimitiveGraphMap_hessian_trace (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : MemLp f 2 (round n)) :
    let U := roundPrimitiveGraphMap hn hl.le (hf.toLp f)
    ∀ᵐ x ∂round n, LinearMap.trace ℝ (Amb n) (roundH2Hess U x).toLinearMap =
      heatApply (kernel n) l f x-f x := by
  intro U
  let F := hf.toLp f
  have hEq := (roundPrimitiveGraphMap_spec hn hl.le F).2
  have hHeat : roundHeatL2At hn l F =ᵐ[round n] heatApply (kernel n) l f := by
    unfold roundHeatL2At
    rw [roundHeatOperator, dite_eq_left hl]
    exact (roundHeatL2_ae (actual_heat_kernel hn) hl F).trans
      (ae_of_all _ (congrFun (heatApply_congr_ae_of_ne_zero (kernel n) hl.ne' hf.coeFn_toLp)))
  filter_upwards [roundH2D_trace_ae U,Lp.coeFn_sub F (roundHeatL2At hn l F),hf.coeFn_toLp,hHeat] with x hx hS hF hP
  change roundH2D n U x = _ at hx
  rw [hEq,hS,Pi.sub_apply,hF,hP] at hx
  linarith only [hx]

end YauGap.Recovery
