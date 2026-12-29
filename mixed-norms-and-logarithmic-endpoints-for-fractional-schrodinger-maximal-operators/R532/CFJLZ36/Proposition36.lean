module
public import R532.CFJLZ36.MaximalSelector

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def interpolationOrder (α σ p:ℝ):ℝ:=(2/p-1)*α/2+2*(1-1/p)*σ

theorem interpolationOrder_pos {α σ p:ℝ}(hα:0<α)(hσ:0<σ)(hp:1<p)(hp2:p<2):
    0< interpolationOrder α σ p:=by
  have hp0:0<p:=by linarith
  have h1:0<2/p-1:=sub_pos.mpr ((lt_div_iff₀ hp0).2 (by linarith))
  have h2:0<1-1/p:=sub_pos.mpr ((div_lt_one hp0).2 hp)
  unfold interpolationOrder;positivity

theorem interpolationOrder_exact {α σ p:ℝ}(hp:1<p):
    interpolationOrder α σ p-σ=(1-2/(p/(p-1)))*(α/2-σ):=by
  have hp0:0<p:=by linarith
  have hd:0<p-1:=by linarith
  unfold interpolationOrder
  field_simp [hp0.ne',hd.ne']
  <;> ring

/-- CFJLZ Proposition 3.6, literal strong maximal estimate on the
physical line, with exactly its original weak (2,2) premise. -/
theorem actual_CFJLZ_prop36 {α σ p:ℝ}(hα:0<α)(hα1:α<1)(hσ:0<σ)(hσ':σ<α/2)
    (hp:1<p)(hp2:p<2)(hWeak:actualMixedWeakBound α σ 0 0 0 2 2 univ):
    ∃C>0,∀f:GlideSchwartz,
    eLpNorm (actualEndpointMaximal α (interpolationOrder α σ p) 0 0 0 f) (ENNReal.ofReal p) volume≤
      ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume:=by
  have hs:=interpolationOrder_pos hα hσ hp hp2
  obtain ⟨hq,hpq,_⟩:=dualExponent hp hp2
  obtain ⟨C,hC,H⟩:=selected_forward_norm hα hα1 hs hσ hσ' hp hq hpq (interpolationOrder_exact hp) hWeak
  exact ⟨C,hC,maximal_of_selected hα hs (by linarith) hC H⟩

theorem interpolationOrder_quarter (α:ℝ){p:ℝ}(hp:1<p):
    interpolationOrder α (α/4) p=α/(2*p):=by
  have hp0:0<p:=by linarith
  unfold interpolationOrder
  field_simp [hp0.ne']
  <;> ring

/-- CFJLZ Proposition 3.7 p<2, consuming only the independently
established critical global weak (2,2) estimate at α/4. -/
theorem actual_CFJLZ_prop37_lt_two_of_weak2 {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p)(hp2:p<2)
    (hWeak:actualMixedWeakBound α (α/4) 0 0 0 2 2 univ):
    ∃C>0,∀f:GlideSchwartz,
      eLpNorm (actualEndpointMaximal α (α/(2*p)) 0 0 0 f) (ENNReal.ofReal p) volume≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume:=by
  simpa only [interpolationOrder_quarter α hp] using
    actual_CFJLZ_prop36 hα hα1 (show 0<α/4 by positivity) (show α/4<α/2 by linarith) hp hp2 hWeak

end
end R532.CFJLZ36
