module
public import R604.ActualPhysicalMarkerZeroFormula
public import R604.ActualSamplingPreparedCell

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def physicalMarkerUnionBudgetPoly (m n s:ℕ):ℕ[X]:=
  1+Polynomial.C (2*s)*(cadMarkerAffineBudgetPoly m n+1)+cadMarkerAffineBudgetPoly m n

/-- All actual physical marker zeros, including degenerate fibers,
in one joint formula for a fixed frequency. The original first
derivative column enters exactly when it exists. -/
theorem actual_physical_marker_union_formula {m n s E:ℕ}{α:Type*}
    (P:SamplingPreparedCell m n s E α)(η:Ambient n):
    ∃R:SAExpr (m+1),R.size≤(physicalMarkerUnionBudgetPoly m n s).eval E∧
      R.degree≤(physicalMarkerUnionBudgetPoly m n s).eval E∧
      ∀z:α,∀u:ℝ,R.holds (concatAmbient (P.y z) (scalarPoint u))↔u∈actualFiberMarkers (P.D z) η:=by
  let B:= (cadMarkerAffineBudgetPoly m n).eval E
  have H:∀k:Fin s×Fin 2,∃Z:SAExpr (m+1),Z.size≤B∧Z.degree≤B∧
      ∀y:Ambient m,∀t:ℝ,Z.holds (concatAmbient y (scalarPoint t))↔y∈P.V k.1∧t∈P.S k.1 y∧⟪η,P.X k.1 k.2.val y t⟫_ℝ=0:=
    fun k=>actual_sampling_zero_formula (P.V k.1) (P.S k.1) (P.X k.1 k.2.val)
      (P.A k.1 k.2.val) (P.hAS _ _) (P.hAD _ _) (P.hA _ _) η
  choose Z hZS hZD hZ using H
  let I:Finset (Fin s×Fin 2):=Finset.univ.filter (fun k=>k.2.val≤P.b k.1)
  let L:=I.toList.map Z
  let R:=SAExpr.orList L
  have hL:∀a∈L,a.size≤B∧a.degree≤B:=by
    intro a ha
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp ha
    exact ⟨hZS k,hZD k⟩
  have hCount:L.length≤2*s:=by
    simp only [L,List.length_map,Finset.length_toList]
    have H:=Finset.card_filter_le (Finset.univ:Finset (Fin s×Fin 2)) (fun k=>k.2.val≤P.b k.1)
    simpa [Fintype.card_prod,mul_comm] using H
  have hB:=SAExpr.orList_bound L hL
  have hp:(physicalMarkerUnionBudgetPoly m n s).eval E=1+2*s*(B+1)+B:=by simp [physicalMarkerUnionBudgetPoly,B]
  refine ⟨R,?_,?_,?_⟩
  · rw [hp]
    have hM:=Nat.mul_le_mul_right (B+1) hCount
    exact hB.1.trans (by omega)
  · rw [hp]
    exact hB.2.trans (by omega)
  · intro z u
    unfold R
    rw [SAExpr.orList_exact]
    constructor
    · rintro ⟨A,hA,hAu⟩
      obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hA
      have hkB: k.2.val≤P.b k.1:=(Finset.mem_filter.mp (Finset.mem_toList.mp hk)).2
      have hCol:= (hZ k (P.y z) u).mp hAu
      have hu:u∈Ioo (P.a z) (P.c z):=P.hDom z k.1 ▸ hCol.2.1
      have hj:k.2.val≤(P.D z k.1).b:=by rw [P.hb];exact hkB
      refine ⟨hu,k.1,k.2.val,le_min hj (by omega),?_⟩
      rw [chainExtended_agrees _ (P.hac z) _ hj hu,←P.hX z k.1 _ hj u hu]
      exact hCol.2.2
    · rintro ⟨hu,i,j,hj,hη⟩
      let k:Fin s×Fin 2:=(i,⟨j,by omega⟩)
      have hLen:j≤(P.D z i).b:=hj.trans (min_le_left _ _)
      have hI:k∈I:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change j≤P.b i;rw [←P.hb z i];exact hLen⟩
      refine ⟨Z k,List.mem_map.mpr ⟨k,Finset.mem_toList.mpr hI,rfl⟩,(hZ k (P.y z) u).mpr ?_⟩
      refine ⟨P.hy z i,?_,?_⟩
      · change u∈P.S i (P.y z)
        rw [P.hDom];exact hu
      · change ⟪η,P.X i j (P.y z) u⟫_ℝ=0
        rw [P.hX z i j hLen u hu,←chainExtended_agrees _ (P.hac z) _ hLen hu]
        exact hη

end
end R604
