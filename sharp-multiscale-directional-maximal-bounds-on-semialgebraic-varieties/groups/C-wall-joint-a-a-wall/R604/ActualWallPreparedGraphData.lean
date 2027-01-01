module
public import R604.PublicPaperVocabulary
public import R604.ActualWallChartPullback
public import R604.ActualWallFiberComponent
public import R604.ActualWallEndpointChainGroups

@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical Topology
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: WallPreparedGraphData

-- Source declaration relocated unchanged to PublicPaperVocabulary: WallPreparedGraphData.chart

-- Source declaration relocated unchanged to PublicPaperVocabulary: WallPreparedGraphData.graphPoint

-- Source declaration relocated unchanged to PublicPaperVocabulary: WallPreparedGraphData.graphPoint_mem

theorem WallPreparedGraphData.graphPoint_continuousOn {m a n s q D:ℕ}
    (P:WallPreparedGraphData m a n s q D){y:Ambient m}(hy:y∈P.Y):
    ContinuousOn (P.graphPoint y) (Ioo (P.l y) (P.r y)):=by
  exact P.chart.continuousOn.comp
    (continuous_concatAmbient_scalar (y:=fun _:ℝ=>y) (t:=id) continuous_const continuous_id).continuousOn
    (fun t ht=>(P.hU y t).2 ⟨hy,ht⟩)

end
end R604
