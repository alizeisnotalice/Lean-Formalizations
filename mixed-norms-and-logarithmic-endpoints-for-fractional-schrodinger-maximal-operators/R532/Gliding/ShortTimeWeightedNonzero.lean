module
public import R532.Gliding.ShortTimeInfinityRate

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section
set_option maxHeartbeats 500000

theorem shortSchwartz_norm_pos {g:GlideSchwartz}(hg:g≠0):0<‖g.toLp 1‖:=by
  classical
  have hExists:∃x:ℝ,g x≠0:=by
    by_contra h
    apply hg
    apply SchwartzMap.ext
    intro x
    change g x=0
    exact Classical.byContradiction (fun H=>h ⟨x,H⟩)
  obtain ⟨x,hx⟩:=hExists
  rw [SchwartzMap.norm_toLp_one]
  exact integral_pos_of_integrable_nonneg_ne_zero (x:=x) g.continuous.norm g.integrable.norm (fun _=>norm_nonneg _) (norm_ne_zero_iff.mpr hx)

theorem shortWeightedInput_zero (s γ:ℝ):shortWeightedInput s γ 0=0:=by
  unfold shortWeightedInput
  rw [map_zero]

theorem shortWeightedInput_nonzero {s γ:ℝ}{f:GlideSchwartz}(hf:f≠0):
    0<‖(shortWeightedInput s γ f).toLp 1‖:=by
  apply shortSchwartz_norm_pos
  intro h
  apply hf
  have H:=shortWeightedInverse s γ f
  rw [h,shortWeightedInput_zero] at H
  exact H.symm

end
end R532
