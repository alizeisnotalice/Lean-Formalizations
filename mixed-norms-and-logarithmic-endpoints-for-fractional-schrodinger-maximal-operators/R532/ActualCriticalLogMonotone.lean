module
public import R532.ActualCriticalLogTransfer
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section

theorem actualCriticalLog_weight_eq (γ:ℝ)(g:GlideSchwartz):
    actualCriticalLogWeighted γ g=mainPaperWeight 0 (-γ) 0 0 g:=rfl

theorem actualCriticalLog_maximal_add (α s γ κ τ a:ℝ)(g:GlideSchwartz):
    actualEndpointMaximal α s γ κ τ (actualCriticalLogWeighted a g)=
      actualEndpointMaximal α s (γ+a) κ τ g:=by
  funext x
  rw [actualCriticalLog_weight_eq]
  simpa only [neg_zero,add_zero] using mainPaperWeight_maximal_transport α s γ κ τ 0 a 0 0 x g

theorem actualCriticalLog_weak_mono {α s γ γ' κ τ:ℝ}{p q:ℝ≥0∞}{U:Set ℝ}
    (hp:1≤p)(hγ:γ≤γ')(H:actualMixedWeakBound α s γ κ τ p q U):
    actualMixedWeakBound α s γ' κ τ p q U:=by
  obtain ⟨A,hA,hB⟩:=H
  obtain ⟨C,hC,hW⟩:=actualCriticalLog_weighted_bound (sub_nonneg.mpr hγ)
  refine ⟨A*C,mul_pos hA hC,?_⟩
  intro g E hE hEU hEP hEF ell hell hAll
  have he:actualEndpointMaximal α s γ κ τ (actualCriticalLogWeighted (γ'-γ) g)=actualEndpointMaximal α s γ' κ τ g:=by
    rw [actualCriticalLog_maximal_add,show γ+(γ'-γ)=γ' by ring]
  rw [←he] at hAll
  rw [ENNReal.ofReal_mul hA.le,mul_assoc]
  exact (hB (actualCriticalLogWeighted (γ'-γ) g) E hE hEU hEP hEF ell hell hAll).trans
    (mul_le_mul_of_nonneg_left (hW p hp g) (by positivity))

end
end R532
