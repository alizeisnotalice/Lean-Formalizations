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

def WallPreparedGraphData.chart {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D):
    CADFreeChart P.S:=⟨m+1,P.e,P.U,P.hUOpen,P.hUNonempty,P.J,P.hJRange,P.hJInverse,P.hJAnalytic⟩

-- Source declaration relocated unchanged to PublicPaperVocabulary: WallPreparedGraphData.graphPoint

theorem WallPreparedGraphData.graphPoint_mem {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    {y:Ambient m}{t:ℝ}(hy:y∈P.Y)(ht:t∈Ioo (P.l y) (P.r y)):
    P.graphPoint y t∈P.S:=
  P.chart.mapsTo ((P.hU y t).2 ⟨hy,ht⟩)

theorem WallPreparedGraphData.graphPoint_continuousOn {m a n s q D:ℕ}
    (P:WallPreparedGraphData m a n s q D){y:Ambient m}(hy:y∈P.Y):
    ContinuousOn (P.graphPoint y) (Ioo (P.l y) (P.r y)):=by
  exact P.chart.continuousOn.comp
    (continuous_concatAmbient_scalar (y:=fun _:ℝ=>y) (t:=id) continuous_const continuous_id).continuousOn
    (fun t ht=>(P.hU y t).2 ⟨hy,ht⟩)

end
end R604
