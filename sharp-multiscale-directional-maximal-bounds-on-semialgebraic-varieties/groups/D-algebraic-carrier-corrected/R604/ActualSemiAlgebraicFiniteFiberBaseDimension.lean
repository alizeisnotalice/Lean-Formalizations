module
public import R604.ActualFiniteFiberDimension

@[expose] public section
namespace R604
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 1500000

/-- Strengthened genuine finite-fiber dimension theorem: the
intrinsic dimension of the original base, not its ambient
dimension, controls the semialgebraic graph. -/
theorem actual_sa_finite_fiber_base_dimH {m n D k:ℕ}{S:Set (Ambient (m+n))}{Z:Set (Ambient m)}
    (hS:SemialgebraicComplexity D S)(hFin:∀y:Ambient m,Set.Finite {z∈S|wallPrefix z=y})
    (hZ:wallPrefix '' S⊆Z)(hDim:realDimensionLE Z k):
    dimH S≤(k:ℝ≥0∞):=by
  have hA:realDimensionLE S (m+n):=by
    intro j hj
    rintro ⟨e,_⟩
    have H:j≤m+n:=by simpa using Fintype.card_le_of_injective e e.injective
    omega
  obtain ⟨L,hL,hProp,hCov,hUnique⟩:=actual_cad_triangular_partition_preparation hS hA
  have hEq:S=⋃A∈L,A.denotation:=by
    ext x
    constructor
    · intro hx;obtain ⟨A,hA,hxA⟩:=hCov x hx;exact mem_iUnion₂.mpr ⟨A,hA,hxA⟩
    · intro hx;obtain ⟨A,hA,hxA⟩:=mem_iUnion₂.mp hx;exact (hProp A hA).1 hxA
  rw [hEq]
  change dimH (⋃ A∈(L:Set (SAExpr (m+n))),A.denotation)≤_
  rw [dimH_bUnion L.finite_toSet.countable]
  refine iSup₂_le fun B hB=>?_
  obtain ⟨hBSub,hNon,hConn,hBS,hBD,A,hAm,hU⟩:=hProp B hB
  have hf:∀y:Ambient m,Set.Finite {z∈B.denotation|wallPrefix z=y}:=
    fun y=>(hFin y).subset (fun z hz=>⟨hBSub hz.1,hz.2⟩)
  have hFree:=actual_triangular_finite_fiber_free_prefix A hf
  let e:Fin A.chart.m↪Fin m:=⟨fun i=>⟨(A.chart.e i).val,hFree i⟩,
    fun i j h=>A.chart.e.injective (Fin.ext (congrArg (fun z:Fin m=>z.val) h))⟩
  have hCoord:∀x:Ambient (m+n),coordinateProjection e (wallPrefix x)=coordinateProjection A.chart.e x:=by
    intro x
    ext i
    change x (Fin.castAdd n (e i))=x (A.chart.e i)
    have he:Fin.castAdd n (e i)=A.chart.e i:=Fin.ext rfl
    rw [he]
  have hImage:A.chart.U⊆coordinateProjection e '' Z:=by
    intro y hy
    let x:=A.chart.f y
    have hx:x∈B.denotation:=A.chart.mapsTo hy
    refine ⟨wallPrefix x,hZ ⟨x,hBSub hx,rfl⟩,?_⟩
    rw [hCoord,A.chart.inverse_coordinates y hy]
  have hM:A.chart.m≤k:=by
    by_contra! h
    exact hDim _ h ⟨e,A.chart.nonemptyU.mono (interior_maximal hImage A.chart.openU)⟩
  rw [←A.chart.range_eq]
  apply A.chart.analyticOnNhd.differentiableOn.dimH_image_le.trans
  apply (dimH_mono (subset_univ _)).trans
  rw [Real.dimH_univ_eq_finrank,ambient_finrank]
  exact_mod_cast hM

/-- Exact fixed-dimensional semialgebraic function image dimension
by projection of its genuine finite-fiber graph. -/
theorem actual_sa_finite_fiber_suffix_dimension {m n D k:ℕ}{S:Set (Ambient (m+n))}{Z:Set (Ambient m)}
    (hS:SemialgebraicComplexity D S)(hFin:∀y:Ambient m,Set.Finite {z∈S|wallPrefix z=y})
    (hZ:wallPrefix '' S⊆Z)(hDim:realDimensionLE Z k):
    realDimensionLE (coordinateProjection (Fin.natAddEmb m (m:=n)) '' S) k:=by
  apply realDimensionLE_of_dimH_le
  exact ((cadFreeCoordinateCLM (Fin.natAddEmb m (m:=n))).lipschitz.dimH_image_le S).trans
    (actual_sa_finite_fiber_base_dimH hS hFin hZ hDim)

end
end R604
