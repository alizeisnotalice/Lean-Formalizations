module
public import R604.ActualPhysicalSampleMarkFormula
public import R604.ActualBooleanColumnChange

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_one_dimensional_predicate_changes {D L:ℕ}(Q:SAExpr 1)(hS:Q.size≤D)(hD:Q.degree≤D)
    (y:ℕ→Ambient 1)(hy:∀j<L,y j 0<y (j+1) 0):
    ((Finset.range L).filter (fun j=>¬(Q.holds (y j)↔Q.holds (y (j+1))))).card≤2*D^2:=by
  have h:=actual_semialgebraic_column_changes (n:=0) Q hS hD (0:Ambient 0) (fun j=>y j 0) hy
  have he:∀j,concatAmbient (0:Ambient 0) (scalarPoint (y j 0))=y j:=by
    intro j;ext i;fin_cases i;rfl
  simpa [he] using h

/-- The original deterministic existence/order/equality change
hypothesis for all samples follows from actual semialgebraic
physical root-height graphs, even at degenerate frequencies. -/
theorem actual_physical_height_change_budget {n s E L:ℕ}{β:Type*}[Fintype β][DecidableEq β]
    (P:SamplingPreparedCell 1 n s E ℕ)(H:Finset β)(x:H→Ambient n×ℝ)
    (hy:∀j<L,P.y j 0<P.y (j+1) 0):
    (actualPhysicalRootMarks P.a P.c P.D P.hac).heightChangeBudget H x L ((physicalMarkChangeBudgetPoly n s).eval E):=by
  let D:=(physicalMarkPredicateBudgetPoly 1 n s).eval E
  let R:=actualPhysicalRootMarks P.a P.c P.D P.hac
  let A:=R.priorityFamily.samplePresent H x
  let h:=fun j a=>(ofLex (R.priorityFamily.sampleKey H x j a)).1
  have hP:(physicalMarkChangeBudgetPoly n s).eval E=4*D^2:=by simp [physicalMarkChangeBudgetPoly,D]
  have hMem:∀a:MarkName β (s*(n+1)^2),
      ((Finset.range L).filter (fun j=>¬(a∈A j↔a∈A (j+1)))).card≤2*D^2:=by
    intro a
    obtain ⟨Q,hS,hD,hQ⟩:=actual_physical_sample_present_formula P H x a
    have H:=actual_one_dimensional_predicate_changes Q hS hD P.y hy
    simpa only [hQ] using H
  have hPair:∀a b:MarkName β (s*(n+1)^2),∀eq:Bool,
      ((Finset.range L).filter (fun j=>¬((if eq then h j a=h j b else h j a<h j b)↔
        (if eq then h (j+1) a=h (j+1) b else h (j+1) a<h (j+1) b)))).card≤2*D^2:=by
    intro a b eq
    obtain ⟨Q,hS,hD,hQ⟩:=actual_physical_sample_pair_formula P H x a b eq
    have H:=actual_one_dimensional_predicate_changes Q hS hD P.y hy
    simpa only [hQ] using H
  rw [hP]
  refine ⟨?_,?_,?_⟩
  · intro a ha
    apply (Finset.card_le_card ?_).trans ((hMem a).trans (by omega))
    intro j hj
    obtain ⟨hL,hD⟩:=Finset.mem_filter.mp hj
    obtain ⟨h1,h2⟩:=Finset.mem_sdiff.mp hD
    exact Finset.mem_filter.mpr ⟨hL,fun hh=>h2 (hh.mp h1)⟩
  · intro a ha
    apply (Finset.card_le_card ?_).trans ((hMem a).trans (by omega))
    intro j hj
    obtain ⟨hL,hD⟩:=Finset.mem_filter.mp hj
    obtain ⟨h1,h2⟩:=Finset.mem_sdiff.mp hD
    exact Finset.mem_filter.mpr ⟨hL,fun hh=>h2 (hh.mpr h1)⟩
  · intro p hp
    let J1:Finset ℕ:=(Finset.range L).filter (fun j=>¬(h j p.1<h j p.2↔h (j+1) p.1<h (j+1) p.2))
    let J2:Finset ℕ:=(Finset.range L).filter (fun j=>¬(h j p.1=h j p.2↔h (j+1) p.1=h (j+1) p.2))
    have hJ1:J1.card≤2*D^2:=hPair p.1 p.2 false
    have hJ2:J2.card≤2*D^2:=hPair p.1 p.2 true
    have hSub:((Finset.range L).filter (fun j=>heightPairChanged (A j) (A (j+1)) (h j) (h (j+1)) p))⊆J1∪J2:=by
      intro j hj
      obtain ⟨hL,_,_,hCh⟩:=Finset.mem_filter.mp hj
      rcases hCh with hh|hh
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL,hh⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL,hh⟩)
    exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (by omega))

end
end R604
