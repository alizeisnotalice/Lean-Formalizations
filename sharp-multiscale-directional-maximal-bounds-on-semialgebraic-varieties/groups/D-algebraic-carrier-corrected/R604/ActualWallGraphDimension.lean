module
public import R604.ActualWallMaximalInterval

@[expose] public section
namespace R604
open Set MeasureTheory Filter MvPolynomial Polynomial
open scoped Classical Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- The CAD coordinate dimension and Hausdorff dimension agree in the
upper-bound direction, by the actual analytic maps of the cells. -/
theorem actual_semialgebraic_dimH_le {n D k:ℕ}{S:Set (Ambient n)}
    (hS:SemialgebraicComplexity D S)(hDim:realDimensionLE S k):
    dimH S≤(k:ℝ≥0∞):=by
  obtain ⟨L,hL,hProp,hCover,hUnique⟩:=actual_cad_semialgebraic_partition_preparation hS hDim
  have hEq:S=⋃A∈L,A.denotation:=by
    ext x
    constructor
    · intro hx
      obtain ⟨A,hA,hxA⟩:=hCover x hx
      exact mem_iUnion₂.mpr ⟨A,hA,hxA⟩
    · intro hx
      obtain ⟨A,hA,hxA⟩:=mem_iUnion₂.mp hx
      exact (hProp A hA).1 hxA
  rw [hEq]
  change dimH (⋃ A ∈ (L:Set (SAExpr n)), A.denotation)≤_
  rw [dimH_bUnion L.finite_toSet.countable]
  refine iSup₂_le fun A hA=>?_
  obtain ⟨hSub,hNon,hConn,hAS,hAD,B,hB,hBU⟩:=hProp A hA
  rw [←B.range_eq]
  have H:=B.analyticOnNhd.differentiableOn.dimH_image_le
  have H':dimH B.U≤(B.m:ℝ≥0∞):=by
    apply (dimH_mono (subset_univ _)).trans_eq
    rw [Real.dimH_univ_eq_finrank,ambient_finrank]
  exact H.trans (H'.trans (by exact_mod_cast hB))

theorem realDimensionLE_of_dimH_le {n k:ℕ}{S:Set (Ambient n)}
    (hS:dimH S≤(k:ℝ≥0∞)):realDimensionLE S k:=by
  intro j hj
  rintro ⟨e,hInt⟩
  have H:dimH (coordinateProjection e '' S)≤dimH S:=
    (cadFreeCoordinateCLM e).lipschitz.dimH_image_le S
  rw [Real.dimH_of_nonempty_interior hInt,ambient_finrank] at H
  have HH:(j:ℝ≥0∞)≤(k:ℝ≥0∞):=H.trans hS
  exact (not_le_of_gt hj) (by exact_mod_cast HH)

/-- Generic frequency dimension drop remains true on an actual
analytic semialgebraic graph in arbitrary original coordinates. This
permits applying the mixed-degree bound directly to an original
coordinate polynomial wall without changing its L exponent. -/
theorem actual_wall_graph_generic_zero_dimension {a n d D:ℕ}{S:Set (Ambient a)}
    (B:CADFreeChart S)(hk:0<B.m)
    (X:Fin d→Ambient a→Ambient n)(hX:∀i,∀z∈S,X i z≠0)
    (A:Fin d→SAExpr (a+n))(hAS:∀i,(A i).size≤D)(hAD:∀i,(A i).degree≤D)
    (hA:∀i z v,(A i).holds (concatAmbient z v)↔z∈S∧v=X i z):
    ∀ᵐξ:Ambient n∂volume,realDimensionLE {z∈S|∃i,⟪ξ,X i z⟫_ℝ=0} (B.m-1):=by
  let V:=fun i y=>X i (B.f y)
  have hV:∀i,∀y∈B.U,V i y≠0:=fun i y hy=>hX i _ (B.mapsTo hy)
  filter_upwards [actual_wall_generic_zero_dimension hk B.U V hV] with ξ hξ
  let Y:={z∈S|∃i,⟪ξ,X i z⟫_ℝ=0}
  let T:={y∈B.U|∃i,⟪ξ,V i y⟫_ℝ=0}
  have hYR:B.f '' T=Y:=by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨B.mapsTo hy.1,hy.2⟩
    · intro hz
      have hzS:=hz.1
      rw [←B.range_eq] at hzS
      obtain ⟨y,hy,rfl⟩:=hzS
      exact ⟨y,⟨hy,hz.2⟩,rfl⟩
  have hT:coordinateProjection B.e '' Y=T:=by
    rw [←hYR,image_image]
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      change coordinateProjection B.e (B.f w)∈T
      rw [B.inverse_coordinates w hw.1]
      exact hw
    · intro hy
      exact ⟨y,hy,B.inverse_coordinates y hy.1⟩
  obtain ⟨b,hbS,hbD,hb⟩:=actual_wall_zero_union_complexity S X A hAS hAD hA ξ
  obtain ⟨c,hcS,hcD,hc⟩:=actual_cad_coordinate_quantitative_qe b hbS hbD B.e
  rw [hb,hT] at hc
  have hTSA:SemialgebraicComplexity _ T:=⟨c,hcS,hcD,hc⟩
  apply realDimensionLE_of_dimH_le
  change dimH Y≤_
  rw [←hYR]
  have H:=((B.analyticOnNhd.mono (show T⊆B.U from fun _ h=>h.1)).differentiableOn).dimH_image_le
  exact H.trans (actual_semialgebraic_dimH_le hTSA hξ)

end
end R604
