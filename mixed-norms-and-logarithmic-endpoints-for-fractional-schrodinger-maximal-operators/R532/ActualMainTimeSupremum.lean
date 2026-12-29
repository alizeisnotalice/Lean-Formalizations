module
public import R532.ActualCriticalLogMonotone
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMain_multiplier_shift_eq (α s γ κ τ t x:ℝ)(f:GlideSchwartz):
    actualEndpointMultiplier α s γ κ τ t x f=
      actualEndpointMultiplier α 1 γ κ τ t x (mainPaperWeight (1-s) 0 0 0 f):=by
  rw [←mainPaperWeight_observe,←mainPaperWeight_observe,mainPaperWeight_add]
  simp only [add_zero]
  congr 2
  ring

theorem actualMain_multiplier_continuous {α:ℝ}(hα:0<α)(s γ κ τ:ℝ)(f:GlideSchwartz):
    Continuous (fun p:ℝ×ℝ=>actualEndpointMultiplier α s γ κ τ p.1 p.2 f):=by
  have he:(fun p:ℝ×ℝ=>actualEndpointMultiplier α s γ κ τ p.1 p.2 f)=fun p=>actualEndpointMultiplier α 1 γ κ τ p.1 p.2 (mainPaperWeight (1-s) 0 0 0 f):=funext (fun p=>actualMain_multiplier_shift_eq α s γ κ τ p.1 p.2 f)
  rw [he]
  exact actualEndpoint_multiplier_continuous hα zero_lt_one γ κ τ _

theorem actualMain_maximal_measurable {α:ℝ}(hα:0<α)(s γ κ τ:ℝ)(f:GlideSchwartz):
    Measurable (actualEndpointMaximal α s γ κ τ f):=by
  unfold actualEndpointMaximal
  apply Measurable.iSup
  intro t
  exact (((actualMain_multiplier_continuous hα s γ κ τ f).comp
    (continuous_const.prodMk continuous_id)).norm.measurable).ennreal_ofReal

/-- The countable clipped-rational implementation of the maximal
operator has exactly the original supremum over every real |t|≤1.
The argument proves this for all real s and logarithm powers. -/
theorem actualMain_real_time_sup {α:ℝ}(hα:0<α)(s γ κ τ x:ℝ)(f:GlideSchwartz):
    actualEndpointMaximal α s γ κ τ f x=
      ⨆ (t:↥{t:ℝ | |t|≤1}),ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ t.val x f‖:=by
  let g:=mainPaperWeight (1-s) 0 0 0 f
  have he:actualEndpointMaximal α s γ κ τ f=actualEndpointMaximal α 1 γ κ τ g:=by
    funext y
    unfold actualEndpointMaximal g
    congr 1
    funext t
    rw [actualMain_multiplier_shift_eq]
  apply le_antisymm
  · unfold actualEndpointMaximal
    refine iSup_le (fun t=>?_ )
    exact le_iSup (fun t:↥{t:ℝ | |t|≤1}=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ t.val x f‖) ⟨actualEndpointTime (t:ℝ),actualEndpointTime_abs _⟩
  · rw [he]
    refine iSup_le (fun t=>?_ )
    rw [actualMain_multiplier_shift_eq]
    exact actualEndpoint_maximal_norm_le hα zero_lt_one t.property γ κ τ x g

end
end R532
