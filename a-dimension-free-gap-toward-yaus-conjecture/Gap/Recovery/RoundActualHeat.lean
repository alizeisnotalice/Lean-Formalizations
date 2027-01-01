module

public import Gap.Core.Heat
public import Gap.Recovery.RoundHeatRough

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Selection Moving YauGap.Limit Heat
open scoped ContDiff Topology

/-- The actual Jacobi kernel gives jointly continuous positive-time scalar
representatives even for signed L² data. The common local bound on the
differentiated series is used only on the physical sphere. -/
theorem actual_roundHeat_jointContinuous {n : ℕ} (hn : 0 < n) :
    RoundHeatJointContinuous (kernel n) := by
  intro f p hp
  let S : Set (ℝ × Amb n) := Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n}
  let F : (ℝ × Amb n) → Amb n → ℝ := fun q y => series n 0 0 q.1 (coord q.2 y) * f y
  let M := ∑' k, majorant n 1 1 (p.1 / 2) k
  have hp' : 0 < p.1 := hp.1
  have hNear : ∀ᶠ q : ℝ × Amb n in 𝓝[S] p, q ∈ S ∧ p.1 / 2 < q.1 :=
    (show ∀ᶠ q : ℝ × Amb n in 𝓝[S] p, q ∈ S from self_mem_nhdsWithin).and
      (continuous_fst.continuousAt.continuousWithinAt.eventually (lt_mem_nhds (half_lt_self hp')))
  have hInt : Integrable (fun y => M * ‖f y‖) (round n) :=
    ((Lp.memLp f).integrable (by norm_num)).norm.const_mul M
  have hMeas : ∀ᶠ q in 𝓝[S] p, AEStronglyMeasurable (F q) (round n) := by
    filter_upwards [hNear] with q hq
    exact ((kernel_slice hn hq.1.1 q.2).continuous.aestronglyMeasurable).mul
      (Lp.stronglyMeasurable f).aestronglyMeasurable
  have hBound : ∀ᶠ q in 𝓝[S] p, ∀ᵐ y ∂round n, ‖F q y‖ ≤ M * ‖f y‖ := by
    filter_upwards [hNear] with q hq
    filter_upwards [round_support n] with y hy
    have hq' : 0 < q.1 := hq.1.1
    have hr := coord_range hn hq.1.2 hy
    simp only [F, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_tsum_le_tsum_norm (summable_term hn 0 0 hq' (coord q.2 y)).norm).trans
    exact (summable_term hn 0 0 hq' (coord q.2 y)).norm.tsum_le_tsum
      (fun k => term_bound hn 0 0 k hq.2.le (by rw [abs_of_nonneg hr.1]; exact hr.2))
      (majorant_summable hn 1 1 (half_pos hp'))
  have hLim : ∀ᵐ y ∂round n, Tendsto (fun q => F q y) (𝓝[S] p) (𝓝 (F p y)) := by
    refine Eventually.of_forall fun y => ?_
    have hQ : Continuous (fun q : ℝ × Amb n => (q.1, coord q.2 y)) :=
      continuous_fst.prodMk ((coord_pair_smooth n).continuous.comp (continuous_snd.prodMk continuous_const))
    have hQ' : ContinuousAt (fun q : ℝ × Amb n => (q.1, coord q.2 y)) p := hQ.continuousAt
    have hSeries : ContinuousAt (fun q : ℝ × ℝ => series n 0 0 q.1 q.2)
        (p.1, coord p.2 y) := series_continuousAt hn 0 0 hp' (coord p.2 y)
    have hC : ContinuousAt (fun q : ℝ × Amb n => series n 0 0 q.1 (coord q.2 y)) p :=
      hSeries.comp (f := fun q : ℝ × Amb n => (q.1, coord q.2 y)) hQ'
    exact (hC.mul (continuousAt_const (y := f y))).continuousWithinAt
  have h := tendsto_integral_filter_of_dominated_convergence _ hMeas hBound hInt hLim
  have hEq (q : ℝ × Amb n) (hq : q ∈ S) : heatApply (kernel n) q.1 f q.2 = ∫ y, F q y ∂round n :=
    congrFun (heatApply_eq (show 0 < q.1 from hq.1) f) q.2
  change Tendsto (fun q : ℝ × Amb n => heatApply (kernel n) q.1 f q.2) (𝓝[S] p)
    (𝓝 (heatApply (kernel n) p.1 f p.2))
  rw [hEq p hp]
  exact h.congr' ((show ∀ᶠ q : ℝ × Amb n in 𝓝[S] p, q ∈ S from self_mem_nhdsWithin).mono
    fun q hq => (hEq q hq).symm)

end YauGap.Recovery
