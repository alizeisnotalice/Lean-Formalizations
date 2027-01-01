module

public import Gap.Recovery.RoundHeatHOneInitial

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter InnerProductSpace Geometry Selection Heat Moving
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The actual heat regularization converges in squared physical L²
for every square-integrable representative. -/
theorem round_heat_mass_initial (hn : 0 < n) {f : Amb n → ℝ} (hf : MemLp f 2 (round n)) :
    Tendsto (fun t => ∫ x, (heatApply (kernel n) t f x-f x)^2 ∂round n)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let F := hf.toLp f
  let hK := actual_heat_kernel hn
  let P := roundHeatOperator hK
  have hc : Tendsto (fun t => P t F) (𝓝[>] (0:ℝ)) (𝓝 (P 0 F)) := by
    exact ((roundHeatOperator_continuousOn hn hK F) (x := 0) le_rfl).mono Ioi_subset_Ici_self
  have h0 : P 0 F = F := by simp [P,roundHeatOperator]
  have hSq := ((hc.sub_const F).norm).pow 2
  rw [h0,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hSq
  apply hSq.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hT : P t F =ᵐ[round n] heatApply (kernel n) t f := by
    unfold P roundHeatOperator
    rw [dite_eq_left ht]
    exact (roundHeatL2_ae hK ht F).trans
      (ae_of_all _ (congrFun (heatApply_congr_ae_of_ne_zero (kernel n) ht.ne' hf.coeFn_toLp)))
  have he : (P t F-F : Lp ℝ 2 (round n)) =ᵐ[round n] fun x => heatApply (kernel n) t f x-f x := by
    filter_upwards [hT,hf.coeFn_toLp,Lp.coeFn_sub (P t F) F] with x hx hy hZ
    rw [hZ,Pi.sub_apply,hx]
    change heatApply (kernel n) t f x-(hf.toLp f) x = _
    rw [hy]
  simpa only [Real.norm_eq_abs,sq_abs] using lp_norm_sq_eq_of_ae _ _ he

/-- A common positive-time sequence yields classical ambient tests
converging in both coordinates of the physical volume H¹ graph. -/
theorem round_heat_approx_volumeHOne (hn : 0 < n)
    {f : Amb n → ℝ} {df : Amb n → Amb n} (h : VolumeHOne f df) :
    let t := fun j : ℕ => ((j : ℝ)+1)⁻¹
    let F := fun j => heatApply (kernel n) (t j) f
    (∀ j, 0 < t j ∧ ContDiff ℝ ∞ (F j)) ∧
      Tendsto (fun j => ∫ x, (F j x-f x)^2 ∂round n) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x, ‖gradS (F j) x-df x‖^2 ∂round n) atTop (𝓝 0) := by
  intro t F
  have ht (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have hInf : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hT : Tendsto t atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_inv_atTop_zero.comp hInf,Eventually.of_forall ht⟩
  exact ⟨fun j => ⟨ht j,round_heatApply_smooth_integrable hn (ht j) (h.1.integrable (by norm_num))⟩,
    (round_heat_mass_initial hn h.1).comp hT,(round_heat_grad_initial hn h).comp hT⟩

end YauGap.Recovery
