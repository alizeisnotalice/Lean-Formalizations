module
public import R532.OS23.ProjectionCor49

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3500000

theorem projectionProperty_direction_monotone {s s' t σ:ℝ}
    (hs:0 ≤ s)(hss':s ≤ s')(h:ProjectionProperty s t σ):
    ProjectionProperty s' t σ:=by
  obtain ⟨e,he,h⟩:=h
  refine ⟨e,he,?_⟩
  intro W hW
  obtain ⟨N,hN⟩:=h W hW
  refine ⟨N,?_⟩
  intro n hn P hP hBox hReg E hE hEbox hGrid hNC
  have hA:1 ≤ (delta n)^(-e):=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos _) (delta_le_one _) (neg_nonpos.mpr he.le)
  exact hN n hn P hP hBox hReg E hE hEbox hGrid (lineNC_lower_exp (delta_pos _) hs hss' hA hNC)

/-- Inclusive endpoint form needed by the actual AD multiscale stage.
The loss is obtained by a genuine small decrease of the direction
dimension; no endpoint regularity assumption is inserted. -/
theorem actual_projection_cor49_endpoint_of_abc (hABC:StrongABCAll)
    {s t η:ℝ}(hs:0 < s)(hst:s ≤ t)(hst2:t ≤ 2-s)(hη:0 < η):
    ProjectionProperty s t ((t-s)/2+η):=by
  let b:=min (s/2) (η/2)
  have hb:0 < b:=lt_min (by positivity) (by positivity)
  have hbs:b ≤ s/2:=min_le_left _ _
  have hbη:b ≤ η/2:=min_le_right _ _
  let s':=s-b
  have hs':0 < s':=by dsimp [s'];linarith
  have hss':s' ≤ s:=by dsimp [s'];linarith
  have hst':s' < t:=by dsimp [s'];linarith
  have hst2':s' < 2-t:=by dsimp [s'];linarith
  have hσ:(t-s')/2 < (t-s)/2+η:=by dsimp [s'];linarith
  exact projectionProperty_direction_monotone hs'.le hss' (actual_projection_cor49_of_abc hABC hs' hst' hst2' hσ)

end
end R532.OS23
