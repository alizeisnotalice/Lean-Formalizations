module
public import R532.ActualAnnularGraphKernel
public import R532.ActualAnnularCFJLZSharpBound

@[expose] public section
namespace R532.AnnularGraph
open MeasureTheory Set Filter R532.CFJLZSelection
open scoped ENNReal NNReal
noncomputable section
variable {E:Set ℝ}
def planeMap (G:AnnularGraph E):ℝ→Plane:=fun u=>(G.X u,G.T u)
theorem planeMap_measurable (G:AnnularGraph E):Measurable G.planeMap:=G.hX.prodMk G.hT

def normalizedPlaneMeasure (G:AnnularGraph E)(U:Set ℝ):Measure Plane:=
  ENNReal.ofReal ((2*G.W)⁻¹) • Measure.map G.planeMap (volume.restrict U)

theorem normalizedPlaneMeasure_finite (G:AnnularGraph E)(U:Set ℝ)
    (hU:volume U≠⊤):IsFiniteMeasure (G.normalizedPlaneMeasure U):=by
  constructor
  rw[normalizedPlaneMeasure,Measure.smul_apply,Measure.map_apply G.planeMap_measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hU)

/-- No assumed square growth: this is the actual normalized pushforward. -/
theorem normalizedPlaneMeasure_growth (G:AnnularGraph E)(U:Set ℝ)(hU:U⊆E)
    (o:Plane)(s:ℝ)(hs:0≤s):
    (G.normalizedPlaneMeasure U) (closedSquare o s)≤ENNReal.ofReal s:=by
  have hW:0<G.W:=by linarith[G.hW]
  have hSQ:MeasurableSet (closedSquare o s):=measurableSet_Icc.prod measurableSet_Icc
  rw[normalizedPlaneMeasure,Measure.smul_apply,Measure.map_apply G.planeMap_measurable
    hSQ,Measure.restrict_apply (G.planeMap_measurable hSQ),smul_eq_mul]
  have hsub:G.planeMap ⁻¹' closedSquare o s ∩ U ⊆
      {w:ℝ|w∈E∧|G.X w-(o.1+s/2)|≤s/2∧|G.T w-(o.2+s/2)|≤s/2}:=by
    intro w hw
    have hpt:G.planeMap w∈closedSquare o s:=hw.1
    have hx:G.X w∈Icc o.1 (o.1+s):=hpt.1
    have ht:G.T w∈Icc o.2 (o.2+s):=hpt.2
    exact ⟨hU hw.2,abs_le.mpr ⟨by linarith[hx.1],by linarith[hx.2]⟩,
      abs_le.mpr ⟨by linarith[ht.1],by linarith[ht.2]⟩⟩
  refine (mul_le_mul_right ((measure_mono hsub).trans (G.closedSquare_preimage_mass _ _ _ hs)) _).trans_eq ?_
  rw[←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  <;> ring

theorem normalizedPlaneMeasure_growth_real (G:AnnularGraph E)(U:Set ℝ)(hU:U⊆E)
    (o:Plane)(s:ℝ)(hs:0≤s):(G.normalizedPlaneMeasure U).real (closedSquare o s)≤s:=by
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (G.normalizedPlaneMeasure_growth U hU o s hs)).trans_eq
    (ENNReal.toReal_ofReal hs)

/-- Exact change from plane integration to real graph parameter. -/
theorem normalizedPlaneMeasure_integral (G:AnnularGraph E)(U:Set ℝ)(f:Plane→ℝ)
    (hf:Measurable f):
    ∫z,f z∂G.normalizedPlaneMeasure U=(2*G.W)⁻¹ * ∫u in U,f (G.planeMap u):=by
  have hW:0<G.W:=by linarith[G.hW]
  rw[normalizedPlaneMeasure,integral_smul_measure]
  rw[integral_map G.planeMap_measurable.aemeasurable hf.aestronglyMeasurable]
  rw[ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
end
end R532.AnnularGraph
