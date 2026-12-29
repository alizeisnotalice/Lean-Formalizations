module
public import R532.ZeroTTSobolev

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform CFJLZ36
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem zeroTT_actualMixedCriticalOrder {α p q:ℝ}(hα:0<α)(hp:1<p)(hp2:p≤2)(hq:2*p≤ q):
    actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)=1/p-1/q:=by
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  have H(p:ℝ)(hp:0<p):((1/(ENNReal.ofReal p):ℝ≥0∞)).toReal=1/p:=by
    rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofReal hp.le]
  unfold actualMixedCriticalOrder actualMixedD actualMixedP actualMixedF
  simp only [H p hp0,H q hq0]
  exact zeroTT_order_max hα hp hp2 hq

theorem actual_zeroTime_q4plus_at_critical {α p q:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p)(hp2:p≤2)(hq:4≤ q):
    ∃C>0,∀f:GlideSchwartz,
      eLpNorm (actualEndpointMaximal α (actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)) 0 0 0 f)
        (ENNReal.ofReal q) volume≤ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume:=by
  rw [zeroTT_actualMixedCriticalOrder hα hp hp2 (by linarith)]
  exact actual_zeroTime_q4plus hα hα1 hp hp2 hq

/-- Original literal mixed critical order after the sole remaining
lower-quadratic-edge interface is discharged by its actual producer. -/
theorem actual_zeroTime_region_at_critical_of_quadraticEdge (hEdge:ZeroTTQuadraticEdgeInput)
    {α p q:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p)(hp2:p≤2)(hq:2*p≤ q):
    ∃C>0,∀f:GlideSchwartz,
      eLpNorm (actualEndpointMaximal α (actualMixedCriticalOrder α (ENNReal.ofReal p) (ENNReal.ofReal q)) 0 0 0 f)
        (ENNReal.ofReal q) volume≤ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume:=by
  rw [zeroTT_actualMixedCriticalOrder hα hp hp2 hq]
  exact actual_zeroTime_region_of_quadraticEdge hEdge hα hα1 hp hp2 hq

end
end R532
