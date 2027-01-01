module
public import R604.ActualGeneralMixedBranchCount
public import R604.ActualCADSemialgebraicPartition
public import R604.ActualProjectiveGeometry
public import R604.ActualProjectionOverlap

@[expose] public section
namespace R604
open Set MeasureTheory Filter MvPolynomial
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_component_subset {X:Type*}[TopologicalSpace X]{S:Set X}
    (C:actualTopologicalComponents S):C.val⊆S:=by
  obtain ⟨z,hz,hC⟩:=C.property
  rw [hC]
  exact connectedComponentIn_subset _ _

theorem actual_component_preconnected {X:Type*}[TopologicalSpace X]{S:Set X}
    (C:actualTopologicalComponents S):IsPreconnected C.val:=by
  obtain ⟨z,hz,hC⟩:=C.property
  rw [hC]
  exact isPreconnected_connectedComponentIn

theorem actual_component_eq_of_mem {X:Type*}[TopologicalSpace X]{S:Set X}
    (C:actualTopologicalComponents S){x:X}(hx:x∈C.val):
    C.val=connectedComponentIn S x:=by
  obtain ⟨z,hz,hC⟩:=C.property
  rw [hC] at hx ⊢
  exact connectedComponentIn_eq hx

/-- Genuine connected components of a semialgebraic carrier are actual
finite unions of its CAD cells, not arbitrarily chosen graph labels. -/
theorem actual_semialgebraic_component_complexity {n D:ℕ}{S:Set (Ambient n)}
    (hS:SemialgebraicComplexity D S)(C:actualTopologicalComponents S):
    ∃E:ℕ,SemialgebraicComplexity E C.val:=by
  obtain ⟨a,haS,haD,ha⟩:=hS
  obtain ⟨L,hCard,hProp,hCov,hUnique⟩:=actual_cad_analytic_set_partition a haS haD
  let H:=L.filter (fun B=>∃x∈B.denotation,x∈C.val)
  have hEq:C.val=⋃B∈H,B.denotation:=by
    ext x
    constructor
    · intro hx
      obtain ⟨B,hB,hxB⟩:=hCov x (ha.symm ▸ actual_component_subset C hx)
      exact mem_iUnion₂.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,x,hxB,hx⟩,hxB⟩
    · intro hx
      obtain ⟨B,hB,hxB⟩:=mem_iUnion₂.mp hx
      obtain ⟨hBL,z,hzB,hzC⟩:=Finset.mem_filter.mp hB
      have H':=hProp B hBL
      have hSub:B.denotation⊆S:=by rw [←ha];exact H'.2.2.1
      rw [actual_component_eq_of_mem C hzC]
      exact H'.2.1.subset_connectedComponentIn hzB hSub hxB
  let b:=SAExpr.orList H.toList
  have hb:b.denotation=C.val:=by
    ext x
    rw [hEq,mem_iUnion₂]
    change b.holds x↔_
    rw [SAExpr.orList_exact]
    simp only [Finset.mem_toList]
    constructor
    · rintro ⟨a,ha,hh⟩
      exact ⟨a,ha,hh⟩
    · rintro ⟨a,ha,hh⟩
      exact ⟨a,ha,hh⟩
  exact ⟨max b.size b.degree,b,le_max_left _ _,le_max_right _ _,hb⟩

/-- Each genuine nonempty intersection with a connected component of
the larger carrier contains a distinct component of the smaller one. -/
theorem actual_component_hit_count {X:Type*}[TopologicalSpace X]{Y S:Set X}
    (hSub:Y⊆S)(hFY:Finite (actualTopologicalComponents Y))
    (I:Finset (actualTopologicalComponents S)):
    (I.filter (fun C=> (C.val∩Y).Nonempty)).card≤Nat.card (actualTopologicalComponents Y):=by
  let T:=I.filter (fun C=> (C.val∩Y).Nonempty)
  have hPick:∀C:T,∃z,z∈C.val.val∧z∈Y:=by
    intro C
    exact (Finset.mem_filter.mp C.property).2
  choose z hz using hPick
  let f:T→actualTopologicalComponents Y:=fun C=>⟨connectedComponentIn Y (z C),z C,(hz C).2,rfl⟩
  have hf:Function.Injective f:=by
    intro C C' h
    apply Subtype.ext
    apply Subtype.ext
    rw [actual_component_eq_of_mem C.val (hz C).1,actual_component_eq_of_mem C'.val (hz C').1]
    exact actual_component_of_subset_eq hSub (hz C).2 (congrArg Subtype.val h)
  letI:=hFY
  have H:=Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at H
  exact H

end
end R604
