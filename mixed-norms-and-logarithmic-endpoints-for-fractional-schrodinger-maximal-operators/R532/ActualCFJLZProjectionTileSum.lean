module
public import R532.ActualCFJLZSmallScaleEnergy

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal Topology

def projectedTileRoster (k R₀:ℝ):Finset GridIndex:=
  Finset.Icc (axisKey 0 (k^2) (-R₀)) (axisKey 0 (k^2) R₀) ×ˢ Finset.Icc (-1:ℤ) 1

theorem projectedTileRoster_rows (k R₀:ℝ):
    ∀Q ∈ projectedTileRoster k R₀,-1 ≤ Q.2∧Q.2 ≤ 1:=by
  intro Q hQ
  exact Finset.mem_Icc.mp (Finset.mem_product.mp hQ).2

theorem projectedTileRoster_cover {k R₀:ℝ}(hk:0<k)(z:Plane)
    (hx:|z.1| ≤ R₀)(ht:|z.2| ≤ k^2):
    gridKey (0,0) (k^2) z ∈ projectedTileRoster k R₀:=by
  have hW:=sq_pos_of_pos hk
  have hX:=abs_le.mp hx
  have H1:=axisKey_mono 0 hW hX.1
  have H2:=axisKey_mono 0 hW hX.2
  have H3:=spatial_rows_from_actual_tile hk (gridKey (0,0) (k^2) z) z (mem_gridSquareAt _ hW _) ht
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨H1,H2⟩,Finset.mem_Icc.mpr H3⟩

theorem projectedTile_spatial_local {k:ℝ}(hk:0<k)(Q:GridIndex)(z:Plane)
    (hz:z ∈ gridSquare (0,0) (k^2) Q):
    |z.1-spatialTileCenter k Q| ≤ k^2:=by
  have H:=hz.1
  simp only [gridOrigin,Set.mem_Ico,zero_add] at H
  unfold spatialTileCenter
  exact abs_le.mpr ⟨by nlinarith only [H.1,sq_nonneg k],by nlinarith only [H.2,sq_nonneg k]⟩

theorem actualProjectionMeasure_univ_time (μ:Measure Plane)(E:Set Plane)(v S k:ℝ)(Q:GridIndex):
    ∀ᵐ z∂actualProjectionMeasure μ E v S k Q,
      z ∈ gridSquare (0,0) (k^2) Q:=by
  unfold actualProjectionMeasure
  rw [ae_iff]
  change Measure.map (projectionMap v S) (μ.restrict (E∩projectionMap v S ⁻¹' gridSquare (0,0) (k^2) Q))
    (gridSquare (0,0) (k^2) Q)ᶜ=0
  rw [Measure.map_apply (projectionMap_measurable _ _) (gridSquare_measurable _ _ _).compl,
    Measure.restrict_apply ((projectionMap_measurable _ _) (gridSquare_measurable _ _ _).compl)]
  have H:projectionMap v S ⁻¹' (gridSquare (0,0) (k^2) Q)ᶜ∩(E∩projectionMap v S ⁻¹' gridSquare (0,0) (k^2) Q)=∅:=by
    ext z
    simp
    tauto
  rw [H,measure_empty]

/-- Exact measure integration under the actual finite grid partition. -/
theorem actualProjectionMeasure_integral_sum (μ:Measure Plane)[IsFiniteMeasure μ]
    (E:Set Plane)(hE:MeasurableSet E)(v S k R₀:ℝ)(hk:0<k)
    (hBound:∀z ∈ E,|(projectionMap v S z).1| ≤ R₀∧|(projectionMap v S z).2| ≤ k^2)
    (f:Plane → ℝ)(hf:Measurable f)(hInt:IntegrableOn (fun z=>f (projectionMap v S z)) E μ):
    (∫z in E,f (projectionMap v S z)∂μ)=
      ∑Q ∈ projectedTileRoster k R₀,∫z,f z∂actualProjectionMeasure μ E v S k Q:=by
  let Qs:=projectedTileRoster k R₀
  let T:=fun Q=>E∩projectionMap v S ⁻¹' gridSquare (0,0) (k^2) Q
  have hW:=sq_pos_of_pos hk
  have hMeas:∀Q,MeasurableSet (T Q):=fun Q=>hE.inter ((projectionMap_measurable _ _) (gridSquare_measurable _ _ _))
  have hDis:(↑Qs:Set GridIndex).PairwiseDisjoint T:=by
    intro Q hQ Q' hQ' hne
    exact Set.disjoint_left.mpr (fun z hz hz'=>Set.disjoint_left.mp (gridSquare_disjoint (0,0) hW hne) hz.2 hz'.2)
  have hCov:E=⋃Q ∈ Qs,T Q:=by
    ext z
    constructor
    · intro hz
      have hB:=hBound z hz
      let q:=gridKey (0,0) (k^2) (projectionMap v S z)
      exact Set.mem_iUnion₂.mpr ⟨q,projectedTileRoster_cover hk _ hB.1 hB.2,hz,mem_gridSquareAt _ hW _⟩
    · intro hz
      obtain ⟨Q,hQ,hz⟩:=Set.mem_iUnion₂.mp hz
      exact hz.1
  have hIntQ:∀Q ∈ Qs,IntegrableOn (fun z=>f (projectionMap v S z)) (T Q) μ:=fun _ _=>hInt.mono_set inter_subset_left
  calc
    _=∑Q ∈ Qs,∫z in T Q,f (projectionMap v S z)∂μ:=by
      conv_lhs=>rw [hCov]
      exact integral_biUnion_finset Qs (fun Q _=>hMeas Q) hDis hIntQ
    _=_:=by
      apply Finset.sum_congr rfl
      intro Q hQ
      unfold actualProjectionMeasure
      rw [integral_map (projectionMap_measurable _ _).aemeasurable hf.aestronglyMeasurable]

end R532.CFJLZSelection
