module
public import R604.ActualPhysicalMarkerChangeBudget

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2500000

theorem sampling_endpoint_graph_exact {m n s E:ℕ}{α:Type*}(P:SamplingPreparedCell m n s E α)
    (z:α)(u:ℝ):
    (P.Aleft.holds (concatAmbient (P.y z) (scalarPoint u))↔u=P.a z)∧
    (P.Aright.holds (concatAmbient (P.y z) (scalarPoint u))↔u=P.c z):=by
  constructor
  · constructor
    · intro h
      have H:=P.hLeft (concatAmbient (P.y z) (scalarPoint u)) h
        (concatAmbient (P.y z) (scalarPoint (P.a z))) (P.hLa z) (fun i=>by simp [concatAmbient_cast])
      have H':=congrArg (fun v=>v (Fin.last m)) H
      simpa [concatAmbient_last] using H'
    · rintro rfl;exact P.hLa z
  · constructor
    · intro h
      have H:=P.hRight (concatAmbient (P.y z) (scalarPoint u)) h
        (concatAmbient (P.y z) (scalarPoint (P.c z))) (P.hRc z) (fun i=>by simp [concatAmbient_cast])
      have H':=congrArg (fun v=>v (Fin.last m)) H
      simpa [concatAmbient_last] using H'
    · rintro rfl;exact P.hRc z

/-- Each actual sample mark name, with both sentinels and the original
fallback for absent objects, has one exact fixed-frequency height
graph. The bound precedes the choice of sample and all column counts. -/
theorem actual_physical_sample_mark_formula {m n s E:ℕ}{β:Type*}[Fintype β][DecidableEq β]
    (P:SamplingPreparedCell m n s E ℕ)(H:Finset β)(x:H→Ambient n×ℝ)
    (a:MarkName β (s*(n+1)^2)):
    let F:=(actualPhysicalRootMarks P.a P.c P.D P.hac).priorityFamily
    ∃G:SAExpr (m+1),G.size≤(physicalMarkHeightBudgetPoly m n s).eval E∧
      G.degree≤(physicalMarkHeightBudgetPoly m n s).eval E∧
      ∀z:ℕ,∀u:ℝ,G.holds (concatAmbient (P.y z) (scalarPoint u))↔u=(ofLex (F.sampleKey H x z a)).1:=by
  dsimp only
  have hB:=physicalMarkHeightBudgetPoly_ge_base m n s E
  cases a with
  | inl i=>
    by_cases hi:i=0
    · refine ⟨P.Aleft,P.hLS.trans hB,P.hLD.trans hB,fun z u=>?_⟩
      simpa [FiniteMarkFamily.sampleKey,BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks,hi] using (sampling_endpoint_graph_exact P z u).1
    · refine ⟨P.Aright,P.hRS.trans hB,P.hRD.trans hB,fun z u=>?_⟩
      simpa [FiniteMarkFamily.sampleKey,BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks,hi] using (sampling_endpoint_graph_exact P z u).2
  | inr p=>
    let F:=(actualPhysicalRootMarks P.a P.c P.D P.hac).priorityFamily
    let η:Ambient n:=(markInput F.default H x p.1).1
    obtain ⟨R,hRS,hRD,hR⟩:=actual_physical_marker_union_formula P η
    obtain ⟨G,hGS,hGD,hG⟩:=actual_physical_ordered_marker_formula P η R hRS hRD hR (p.2.val+1)
    have hL:=physicalMarkHeightBudgetPoly_ge_order m n s E (p.2.val+1) (Nat.succ_le_of_lt p.2.isLt)
    refine ⟨G,hGS.trans hL,hGD.trans hL,fun z u=>?_⟩
    exact hG z u

theorem actual_physical_sample_present_formula {m n s E:ℕ}{β:Type*}[Fintype β][DecidableEq β]
    (P:SamplingPreparedCell m n s E ℕ)(H:Finset β)(x:H→Ambient n×ℝ)
    (a:MarkName β (s*(n+1)^2)):
    let F:=(actualPhysicalRootMarks P.a P.c P.D P.hac).priorityFamily
    ∃Q:SAExpr m,Q.size≤(physicalMarkPredicateBudgetPoly m n s).eval E∧
      Q.degree≤(physicalMarkPredicateBudgetPoly m n s).eval E∧
      ∀z:ℕ,Q.holds (P.y z)↔a∈F.samplePresent H x z:=by
  dsimp only
  let F:=(actualPhysicalRootMarks P.a P.c P.D P.hac).priorityFamily
  have hBudget:1≤(physicalMarkPredicateBudgetPoly m n s).eval E:=by
    rw [physicalMarkPredicateBudgetPoly_eval]
    simp [cadExistBlockBudget,cadQEBudget]
  cases a with
  | inl i=>
    exact ⟨.truth,by simpa [SAExpr.size] using hBudget,by simp [SAExpr.degree],fun z=>by simp [SAExpr.holds,FiniteMarkFamily.samplePresent]⟩
  | inr p=>
    by_cases hp:p.1∈H
    · obtain ⟨G,hGS,hGD,hG⟩:=actual_physical_sample_mark_formula P H x (.inr p)
      have hC:=physicalMarkHeightBudgetPoly_ge_base m n s E
      obtain ⟨Q,hQS,hQD,hQ⟩:=actual_marker_pair_predicate P.y
        (fun z=>(ofLex (F.sampleKey H x z (.inr p))).1) P.c G P.Aright false hGS hGD
        (P.hRS.trans hC) (P.hRD.trans hC) hG (fun z u=>(sampling_endpoint_graph_exact P z u).2)
      refine ⟨Q,by rw [physicalMarkPredicateBudgetPoly_eval];exact hQS,by rw [physicalMarkPredicateBudgetPoly_eval];exact hQD,?_⟩
      intro z
      simpa [F,FiniteMarkFamily.sampleKey,FiniteMarkFamily.samplePresent,BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks,hp] using hQ z
    · exact ⟨.falsity,by simpa [SAExpr.size] using hBudget,by simp [SAExpr.degree],fun z=>by simp [SAExpr.holds,FiniteMarkFamily.samplePresent,hp]⟩

theorem actual_physical_sample_pair_formula {m n s E:ℕ}{β:Type*}[Fintype β][DecidableEq β]
    (P:SamplingPreparedCell m n s E ℕ)(H:Finset β)(x:H→Ambient n×ℝ)
    (a b:MarkName β (s*(n+1)^2))(eq:Bool):
    let F:=(actualPhysicalRootMarks P.a P.c P.D P.hac).priorityFamily
    ∃Q:SAExpr m,Q.size≤(physicalMarkPredicateBudgetPoly m n s).eval E∧
      Q.degree≤(physicalMarkPredicateBudgetPoly m n s).eval E∧
      ∀z:ℕ,Q.holds (P.y z)↔(if eq then (ofLex (F.sampleKey H x z a)).1=(ofLex (F.sampleKey H x z b)).1 else
        (ofLex (F.sampleKey H x z a)).1<(ofLex (F.sampleKey H x z b)).1):=by
  dsimp only
  let F:=(actualPhysicalRootMarks P.a P.c P.D P.hac).priorityFamily
  obtain ⟨G,hGS,hGD,hG⟩:=actual_physical_sample_mark_formula P H x a
  obtain ⟨H',hHS,hHD,hH⟩:=actual_physical_sample_mark_formula P H x b
  obtain ⟨Q,hQS,hQD,hQ⟩:=actual_marker_pair_predicate P.y
    (fun z=>(ofLex (F.sampleKey H x z a)).1) (fun z=>(ofLex (F.sampleKey H x z b)).1)
    G H' eq hGS hGD hHS hHD hG hH
  exact ⟨Q,by rw [physicalMarkPredicateBudgetPoly_eval];exact hQS,by rw [physicalMarkPredicateBudgetPoly_eval];exact hQD,hQ⟩

end
end R604
