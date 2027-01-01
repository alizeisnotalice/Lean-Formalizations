module

public import Gap.Recovery.RoundTraceSmoothing
public import Gap.Recovery.RoundHeatRough
public import Gap.Selection.UniformGraphResolvent
public import Gap.Core.Heat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Heat Recovery
open scoped ContDiff Topology InnerProductSpace

/-- Positive-time physical heat gives uniformly bounded smooth
representatives converging in the full second-order sphere graph. -/
theorem bounded_round_heat_graph_approximation {n : ℕ} (hn : 0 < n)
    (z : RoundDomain n) {B : ℝ} (hz : ∀ᵐ x ∂round n, |roundH2Value z x| ≤ B) :
    ∃ (f : ℕ → Amb n → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j)),
      (∀ j x, ‖x‖ = Real.sqrt n → |f j x| ≤ B) ∧
      Tendsto (fun j => smoothRoundH2 (round n) (round_support n) (f j) (hf j)) atTop (𝓝 z) := by
  let t (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹
  let hK := actual_heat_kernel hn
  let P := roundHeatOperator hK
  let T := uniformConstantGraphShift hn zero_lt_one zero_lt_one
  let f (j : ℕ) := heatApply (kernel n) (t j) (roundH2Value z)
  have ht (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have hf (j : ℕ) : ContDiff ℝ ∞ (f j) := roundHeatL2_smooth hK (ht j) (roundH2Value z)
  refine ⟨f,hf,fun j _ hx => round_heatKernel_apply_abs_le_ae hK (roundH2Value z) B hz (ht j) hx,?_⟩
  let v (j : ℕ) := smoothRoundH2 (round n) (round_support n) (f j) (hf j)
  have hv (j : ℕ) : roundH2Value (v j) = P (t j) (roundH2Value z) := by
    unfold P roundHeatOperator
    rw [dite_eq_left (ht j)]
    exact (roundHeatL2_eq_toLp hK (ht j) (roundH2Value z)).symm
  have hT (j : ℕ) : v j = T.symm (P (t j) (T z)) := by
    apply T.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact shiftedRoundLoad_after_smoothing hn 1 (P (t j)) (roundHeatOperator_symmetric hK (t j))
      (fun g => by
        simpa only [P,roundHeatOperator,dite_eq_left (ht j)] using
          roundHeatL2_commutes_smooth hn hK (joint_laplacian hn) (ht j) g)
      z (v j) (hv j)
  have hInf : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have htend : Tendsto t atTop (𝓝[≥] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_inv_atTop_zero.comp hInf,Eventually.of_forall fun j => (ht j).le⟩
  have hcont : Tendsto (fun r => P r (T z)) (𝓝[≥] (0:ℝ)) (𝓝 (P 0 (T z))) :=
    (roundHeatOperator_continuousOn hn hK (T z)) (x := 0) le_rfl
  have ha := hcont.comp htend
  have h0 : P 0 (T z) = T z := by simp [P,roundHeatOperator]
  change Tendsto (fun j => P (t j) (T z)) atTop (𝓝 (P 0 (T z))) at ha
  rw [h0] at ha
  have h := (T.symm.continuous.tendsto (T z)).comp ha
  rw [T.symm_apply_apply] at h
  exact h.congr (fun j => (hT j).symm)

end YauGap.Endpoint
