module
public import R545.ActualGraphCoordinates
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section

def graphProductMap (d:ℕ)(p:EVec d×ℝ):EVec (d+1):=graphAppend p.1 p.2

theorem graphProductMap_preserving (d:ℕ):
    MeasurePreserving (graphProductMap d) (volume.prod volume) volume:=by
  let T:=fun p:EVec d×ℝ =>
    (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _:Fin (d+1)=>ℝ) (Fin.last d)).symm
      (p.2,WithLp.ofLp p.1)):EVec (d+1))
  have hA:MeasurePreserving (WithLp.ofLp:(EVec d)→(Fin d→ℝ)) volume volume:=
    PiLp.volume_preserving_ofLp (Fin d)
  have hB:MeasurePreserving (fun p:EVec d×ℝ=>(p.2,WithLp.ofLp p.1))
      (volume.prod volume) (volume.prod volume):=
    (MeasurePreserving.prod (MeasurePreserving.id volume) hA).comp Measure.measurePreserving_swap
  have H:MeasurePreserving T (volume.prod volume) volume:=
    (PiLp.volume_preserving_toLp (Fin (d+1))).comp
      (((volume_preserving_piFinSuccAbove (fun _:Fin (d+1)=>ℝ) (Fin.last d)).symm _).comp hB)
  convert H using 1
  ext p i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp[T,graphProductMap,graphAppend,MeasurableEquiv.piFinSuccAbove_symm_apply]
  · simp[T,graphProductMap,graphAppend,MeasurableEquiv.piFinSuccAbove_symm_apply]

def graphFrequencyBox (d:ℕ)(R:ℝ):Set (EVec d×ℝ):=closedBall 0 R ×ˢ Icc (-R) R

theorem graphFrequencyBox_measurable (d:ℕ)(R:ℝ):MeasurableSet (graphFrequencyBox d R):=
  measurableSet_closedBall.prod measurableSet_Icc

theorem graphProduct_ball_preimage_subset {d:ℕ}(R:ℝ):
    graphProductMap d ⁻¹' ball 0 R ⊆ graphFrequencyBox d R:=by
  intro p hp
  have H:‖graphAppend p.1 p.2‖<R:=by simpa[graphProductMap,mem_ball,dist_zero_right] using hp
  refine ⟨?_,?_⟩
  · simpa[mem_closedBall,dist_zero_right] using ((graphAppend_base_norm_le p.1 p.2).trans H.le)
  · have h:=abs_le.mp ((graphAppend_height_le p.1 p.2).trans H.le)
    exact ⟨h.1,h.2⟩

theorem graphProduct_ball_moment_le {d:ℕ}(R:ℝ)(f:EVec (d+1)→ℝ≥0∞)(hf:Measurable f):
    (∫⁻ξ in ball 0 R,f ξ)≤∫⁻p in graphFrequencyBox d R,f (graphProductMap d p)∂volume.prod volume:=by
  rw[←lintegral_indicator measurableSet_ball]
  rw[←(graphProductMap_preserving d).lintegral_comp (hf.indicator measurableSet_ball)]
  rw[show (fun p=>((ball (0:EVec (d+1)) R).indicator f) (graphProductMap d p))=
      ((graphProductMap d ⁻¹' ball 0 R).indicator (f∘graphProductMap d)) from by
    funext p
    by_cases h:p∈graphProductMap d ⁻¹' ball 0 R
    · simp[Set.mem_preimage.mp h,h]
    · simp[show graphProductMap d p∉ball 0 R from h,h]]
  rw[lintegral_indicator ((graphProductMap_preserving d).measurable measurableSet_ball)]
  exact lintegral_mono_set (graphProduct_ball_preimage_subset R)

end
end R545.Actual
