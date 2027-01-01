module
public import R604.ActualWallEndpointComparisonGraph
public import R604.ActualWallCurveInputPartition

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical Topology InnerProductSpace
noncomputable section

/-- Every bounded open vertical fiber interval in the actual
graph complement lies in the unique connected component of its
original label. The map is into the original graph coordinates,
so the wall need not be polynomial in the free coordinates. -/
theorem actual_wall_fiber_in_component {k:ℕ}(T:Set (Ambient k))
    (J:ℝ→Ambient k)(S:Set ℝ)(hJ:ContinuousOn J S)
    {u v t:ℝ}(hOpen:IsOpen S)(hBound:S⊆Ioo u v)
    (hS:∀x∈S,J x∈T)(ht:t∈S):
    ∃ l r:ℝ, maximalWallInterval S l r∧t∈Ioo l r∧u≤l∧r≤v∧
      J '' Ioo l r⊆connectedComponentIn T (J t):=by
  obtain ⟨l,r,hI,hT,hl,hr⟩:=maximalWallInterval_exists hOpen hBound ht
  refine ⟨l,r,hI,hT,hl,hr,?_⟩
  apply (isPreconnected_Ioo.image J (hJ.mono hI.2.1)).subset_connectedComponentIn
  · exact ⟨t,hT,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hS x (hI.2.1 hx)

/-- Every bad frequency on a chosen actual fiber belongs to the
original graph component's exact union of column zero sets. This
explicitly matches active chain columns, without zero-padding the
projection frequency family. -/
theorem actual_wall_fiber_bad_subset {k n s d:ℕ} {a c u v:ℝ}
    (D:Fin s→FiberChainData n a c)(X:Fin d→Ambient k→Ambient n)
    (J:ℝ→Ambient k)(C:Set (Ambient k))
    (hC:J '' Ioo u v⊆C)
    (hX:∀i:Fin s,∀j≤(D i).b,∃h:Fin d,∀x∈Ioo u v,
      X h (J x)=chainExtended (D i) j x):
    curveBadSet D u v⊆wallFrequencySet C X:=by
  intro ξ hξ
  obtain ⟨i,hi⟩:=mem_iUnion.mp hξ
  obtain ⟨j,hj,x,hx,h0⟩:=hi
  obtain ⟨h,hh⟩:=hX i j hj
  exact ⟨J x,hC ⟨x,hx,rfl⟩,h,by rw [hh x hx];exact h0⟩

end
end R604
