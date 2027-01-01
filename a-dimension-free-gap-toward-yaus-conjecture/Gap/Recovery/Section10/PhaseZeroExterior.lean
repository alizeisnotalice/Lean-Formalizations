module
public import Gap.Recovery.Section10.CommonCoefficientMixedDifferenceEventually
public import Gap.Recovery.Section10.ActualPhaseP32ExteriorFamily
@[expose] public noncomputable section
namespace YauGap.Endpoint
open MeasureTheory Filter Set Geometry Heat Selection Moving Mixed
open scoped ENNReal NNReal InnerProductSpace ContDiff Topology

def zeroDyadicExteriorFamily (n:ℕ)(R:Finset ℕ)(T:ℝ):DyadicExteriorFamily n R T where
  form:=fun _=>0
  derivative:=fun _=>0
  formLp:=MemLp.zero
  derivativeLp:=MemLp.zero
  formSlice:=fun _=>0
  derivativeSlice:=fun _=>0
  formRep:=ae_of_all _ fun _=>Lp.coeFn_zero _ _ _
  derivativeRep:=ae_of_all _ fun _=>Lp.coeFn_zero _ _ _
  exteriorSlice:=ae_of_all _ fun _=>exterior_iff_mem_closedGraph.mpr
    (show (0,0)∈(smoothExteriorGraph n).topologicalClosure from (smoothExteriorGraph n).topologicalClosure.zero_mem)
end YauGap.Endpoint
