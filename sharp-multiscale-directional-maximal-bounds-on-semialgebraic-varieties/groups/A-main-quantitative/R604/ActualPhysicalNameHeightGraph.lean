module
public import R604.ActualPhysicalOrderedMarkerGraph
public import R604.ActualSamplingColumnReindex
public import R604.ActualPhysicalMarkerChangeBudget

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def physicalNameHeight {m n s E:ℕ}{α β:Type*}(P:SamplingPreparedCell m n s E α)
    (R:β→Ambient n×ℝ)(z:α):MarkName β (s*(n+1)^2)→ℝ
  | .inl i => if i=0 then P.a z else P.c z
  | .inr (i,k) => orderedMarkerHeight (P.D z) (R i).1 (k.val+1)

theorem actual_physical_name_height_graph {m n s E:ℕ}{α β:Type*}
    (P:SamplingPreparedCell m n s E α)(R:β→Ambient n×ℝ)(a:MarkName β (s*(n+1)^2)):
    ∃G:SAExpr (m+1),lastCoordinateGraph G.denotation∧G.size≤(physicalMarkHeightBudgetPoly m n s).eval E∧
      G.degree≤(physicalMarkHeightBudgetPoly m n s).eval E∧
      ∀z:α,∀u:ℝ,G.holds (concatAmbient (P.y z) (scalarPoint u))↔u=physicalNameHeight P R z a:=by
  have hB:=physicalMarkHeightBudgetPoly_ge_base m n s E
  cases a with
  | inl i=>
    by_cases hi:i=0
    · refine ⟨P.Aleft,P.hLeft,P.hLS.trans hB,P.hLD.trans hB,fun z u=>?_⟩
      simpa [physicalNameHeight,hi] using (sampling_endpoint_graph_exact P z u).1
    · refine ⟨P.Aright,P.hRight,P.hRS.trans hB,P.hRD.trans hB,fun z u=>?_⟩
      simpa [physicalNameHeight,hi] using (sampling_endpoint_graph_exact P z u).2
  | inr p=>
    let η:Ambient n:=(R p.1).1
    obtain ⟨A,hAS,hAD,hA⟩:=actual_physical_marker_union_formula P η
    obtain ⟨G,hGraph,hGS,hGD,hG⟩:=actual_physical_ordered_marker_formula_graph P η A hAS hAD hA (p.2.val+1)
    have hL:=physicalMarkHeightBudgetPoly_ge_order m n s E (p.2.val+1) (Nat.succ_le_of_lt p.2.isLt)
    exact ⟨G,hGraph,hGS.trans hL,hGD.trans hL,hG⟩

theorem actual_physical_name_height_column {m n s E:ℕ}{α β:Type*}[Fintype β][DecidableEq β]
    (P:SamplingPreparedCell m n s E α)(col:ℕ→α)(R:β→Ambient n×ℝ)
    (z:α)(j:ℕ)(hy:P.y z=P.y (col j))(a:MarkName β (s*(n+1)^2)):
    let C:=P.reindex col
    let F:=(actualPhysicalRootMarks C.a C.c C.D C.hac).priorityFamily
    physicalNameHeight P R z a=(ofLex (F.sampleKey Finset.univ (fun i=>R i.val) j a)).1:=by
  dsimp only
  obtain ⟨ha,hc,hRoot⟩:=actual_sampling_same_base P hy
  cases a with
  | inl i=>
    by_cases h:i=0 <;> simp [physicalNameHeight,SamplingPreparedCell.reindex,
      FiniteMarkFamily.sampleKey,BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks,h,ha,hc]
  | inr p=>
    simpa [physicalNameHeight,SamplingPreparedCell.reindex,FiniteMarkFamily.sampleKey,
      BorelHeightMarkFamily.priorityFamily,actualPhysicalRootMarks,markInput_full] using
      actual_sampling_same_base_ordered_height P hy (R p.1).1 (p.2.val+1)

end
end R604
