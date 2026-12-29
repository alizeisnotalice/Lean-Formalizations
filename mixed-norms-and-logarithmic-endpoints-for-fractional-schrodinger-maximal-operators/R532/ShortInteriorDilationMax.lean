module
public import R532.ShortInteriorDilation

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorDilation_max {α A T:ℝ}(hA:0<A)(f:GlideSchwartz)(x:ℝ):
    shortDifferenceMaximal α T (shortInteriorDilation A hA f) x=
    shortDifferenceMaximal α (T*A^α) f (A*x):=by
  unfold shortDifferenceMaximal
  have ha:0<A^α:=Real.rpow_pos_of_pos hA _
  apply le_antisymm
  · apply iSup_le; intro t
    rw [shortInteriorDilation_observe hA]
    exact le_iSup (fun u:{t:ℝ//|t|≤T*A^α}=>ENNReal.ofReal ‖shortDifferenceObserve α u.val f (A*x)‖)
      ⟨t.val*A^α,by rw [abs_mul,abs_of_pos ha];exact mul_le_mul_of_nonneg_right t.property ha.le⟩
  · apply iSup_le; intro t
    have h:(|t.val/A^α|≤T):=by rw [abs_div,abs_of_pos ha,div_le_iff₀ ha];exact t.property
    have H:=le_iSup (fun u:{t:ℝ//|t|≤T}=>ENNReal.ofReal ‖shortDifferenceObserve α u.val (shortInteriorDilation A hA f) x‖) ⟨t.val/A^α,h⟩
    rw [shortInteriorDilation_observe hA,div_mul_cancel₀ _ ha.ne'] at H
    exact H

theorem shortInteriorDilation_maxnorm {α A T q:ℝ}(hA:0<A)(hq:0<q)(f:GlideSchwartz):
    shortInteriorMaxNorm α T q (shortInteriorDilation A hA f)=
    ENNReal.ofReal (A^(-1/q))*shortInteriorMaxNorm α (T*A^α) q f:=by
  unfold shortInteriorMaxNorm
  simp_rw [shortInteriorDilation_max hA]
  rw [shortInteriorLIntegral_scale hA ((shortDifferenceMaximal_measurable α (T*A^α) f).pow_const q),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ←Real.rpow_neg_one,←Real.rpow_mul hA.le,show (-1:ℝ)*(1/q)= -1/q by ring]

end
end R532
