module
public import R532.ActualAnnularNarrowMax

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

def gridCellOrigin (s:ℝ)(i:ℤ×ℤ):Plane:=((i.1:ℝ)*s,(i.2:ℝ)*s)

theorem gridCell_plane (G:AnnularGraph E)(s:ℝ)(i:ℤ×ℤ)(u:ℝ)(hu:u∈G.gridCell s i):
    G.planeMap u∈halfOpenSquare (gridCellOrigin s i) s:=by
  constructor
  · exact ⟨hu.2.1.1,by simpa [Int.cast_add,add_mul,AnnularGraph.planeMap,gridCellOrigin] using hu.2.1.2⟩
  · exact ⟨hu.2.2.1,by simpa [Int.cast_add,add_mul,AnnularGraph.planeMap,gridCellOrigin] using hu.2.2.2⟩

def cellBroadSet (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (f:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))
    (K β ζ:ℝ)(i:ℤ×ℤ):Set ℝ:=
  G.gridCell (K^2) i ∩ G.planeMap ⁻¹' annularSharpBroad P.phi (annularFrequencyRep f χ)
    (halfOpenSquare (gridCellOrigin (K^2) i) (K^2)) K β ζ

theorem cellBroadSet_measurable (P:AnnularPhase (-2) 2)(G:AnnularGraph E)
    (hE:MeasurableSet E)(χ:ℝ→ℂ)(B:ℝ)(hB:0≤B)(hχ:Measurable χ)(hφ:Measurable P.phi)
    (hχB:∀ξ,‖χ ξ‖≤B)
    (hχSupp:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)
    (f:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))
    (K β ζ:ℝ)(i:ℤ×ℤ):
    MeasurableSet (P.cellBroadSet G χ f K β ζ i):=by
  have hL:MemLp (annularFrequencyRep f χ) 2 volume:=(annularFrequencyRep_L2 f χ B hB hχ hχB).1
  have hs:∀ᵐ ξ∂volume,ξ∈Icc (-(9/8:ℝ)) (9/8)∨annularFrequencyRep f χ ξ=0:=ae_of_all _ fun ξ=>by
    by_cases h:ξ∈Icc (-(9/8:ℝ)) (9/8)
    · exact Or.inl h
    · right
      have H:=hχSupp ξ (by simpa [neg_div] using h)
      by_cases hξ:ξ∈Ioc (-2:ℝ) 2 <;> simp [annularFrequencyRep,hξ,H]
  have HI:=compact_frequency_integrable _ hL hs
  unfold cellBroadSet
  exact (G.gridCell_measurable hE _ _).inter (G.planeMap_measurable
    (annularSharpBroad_measurable P.phi _ hφ (annularFrequencyRep_measurable f χ hχ) HI _
      (halfOpenSquare_measurable _ _) _ _ _))
end
end R532.AnnularPhase
