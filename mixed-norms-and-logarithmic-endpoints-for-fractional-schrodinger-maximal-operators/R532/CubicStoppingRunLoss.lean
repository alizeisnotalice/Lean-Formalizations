module
public import R532.CubicStoppingRun

@[expose] public section
namespace R532
open MeasureTheory Set Finset FourierTransform
open scoped SchwartzMap FourierTransform ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

theorem CubicStopRun.lost_subset {S W U A M}(R:CubicStopRun S W U A M)(n:ℕ)
    (Bad:Set ℝ)(hBad:∀j < n,{x|A < ‖W (R.state j).raw x‖}⊆Bad):
    Icc (-S.B) S.B \ cubicParentUnion (R.state n).P ⊆
      Bad ∪ ⋃j∈Finset.range n,R.trimmed j:=by
  induction n with
  |zero=>rw [R.initial_set];simp
  |succ n ih=>
    intro x hx
    have hOld:¬x∈cubicParentUnion (R.state n).P ∨ x∈cubicParentUnion (R.state n).P:=(em _).symm
    rcases hOld with h|h
    · have hh:=ih (fun j hj=>hBad j (by omega)) ⟨hx.1,h⟩
      rcases hh with hh|hh
      · exact Or.inl hh
      · obtain ⟨j,hj,hxj⟩:=Set.mem_iUnion₂.mp hh
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by have H:=Finset.mem_range.mp hj;omega),hxj⟩)
    · by_cases hG:x∈cubicParentUnion ((R.state n).good S W A)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (by omega),hG,hx.2⟩)
      · exact Or.inl (hBad n (by omega) (cubicGoodParents_stop (R.state n).P (W (R.state n).raw) A ⟨h,hG⟩))

theorem CubicStopRun.lost_measure {S W U A M}(R:CubicStopRun S W U A M)(n:ℕ)
    (Bad:Set ℝ)(hBad:∀j < n,{x|A < ‖W (R.state j).raw x‖}⊆Bad):
    volume (Icc (-S.B) S.B \ cubicParentUnion (R.state n).P)  ≤ 
      volume Bad+ ∑j∈Finset.range n,ENNReal.ofReal (S.loss j):=calc
    _  ≤  volume (Bad ∪ ⋃j∈Finset.range n,R.trimmed j):=measure_mono (R.lost_subset n Bad hBad)
    _  ≤  volume Bad+volume (⋃j∈Finset.range n,R.trimmed j):=measure_union_le _ _
    _  ≤  volume Bad+ ∑j∈Finset.range n,ENNReal.ofReal (S.loss j):=by
      gcongr
      exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun j hj=>(R.step j).2.2))

theorem cubic_stop_run_lost_HL:
    ∃C:ℝ,0 < C ∧ ∀ S W U A M (R:CubicStopRun S W U A M) (n:ℕ)(t:ℝ),0 < t→ C*t ≤ A →
      (∫⁻y,ENNReal.ofReal (‖W (R.state n).raw y‖^2))≠∞ →
      volume (Icc (-S.B) S.B \ cubicParentUnion (R.state n).P)  ≤ 
      ENNReal.ofReal (4/t^2)*(∫⁻y,ENNReal.ofReal (‖W (R.state n).raw y‖^2))+
      ∑j∈Finset.range n,ENNReal.ofReal (S.loss j):=by
  obtain ⟨C,hC,hHL⟩:=cubic_stop_run_HL
  refine ⟨C,hC,?_⟩
  intro S W U A M R n t ht hAt hFin
  let Bad:=cubicHLBad (fun y=>ENNReal.ofReal (‖W (R.state n).raw y‖^2)) (t^2)
  have hBad:∀j < n,{x|A < ‖W (R.state j).raw x‖}⊆Bad:=by
    intro j hj x hx
    by_contra h
    have H:=hHL S W U A M R n t ht x h j hj.le
    have hh:A < ‖W (R.state j).raw x‖:=hx
    linarith
  exact (R.lost_measure n Bad hBad).trans (add_le_add (cubicHLBad_measure _ (A:=t^2) (by positivity) hFin) le_rfl)

end
end R532
