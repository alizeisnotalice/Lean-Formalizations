module
public import R532.ActualOtherEdgeTimeSplit
public import R532.ZeroTTOtherEdgeEnergy
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function CFJLZ36
open scoped Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2500000

theorem otherEdgeWeightedRaw_eq (α:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):
    otherEdgeWeightedRaw α T g η=adjointFrequency α (zeroTTWeight 4) T g η:=by
  unfold otherEdgeWeightedRaw adjointFrequency otherEdgeRaw adjointRaw adjointPhase zeroTTWeight
  norm_num

theorem otherEdge_restricted_energy_actual {α:ℝ}(hα:0<α)(hα1:α<1):
    ∃D≥0,OtherEdgeRestrictedEnergy α D:=by
  obtain ⟨D,hD,hBound⟩:=otherEdge_restricted_frequency_energy_actual hα hα1
  refine ⟨D,hD,?_⟩
  intro T hT ht g hg hI E hE hEV hB hOff
  simp_rw[otherEdgeWeightedRaw_eq]
  exact hBound T hT ht g hg hI E hE hEV hB hOff

end
end R532
