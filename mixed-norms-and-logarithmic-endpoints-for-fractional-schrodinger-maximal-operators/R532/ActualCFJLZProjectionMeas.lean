module
public import R532.ActualCFJLZProjectionLabels

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem projectionBox_joint_measurable (v S r:ℝ):
    MeasurableSet {p:Plane×Plane|p.2∈projectionBox v S r p.1}:=by
  have hT:Measurable (fun p:Plane×Plane=>p.2.2-p.1.2):=(measurable_snd.snd).sub measurable_fst.snd
  have hX:Measurable (fun p:Plane×Plane=>p.2.1-p.1.1+v*(p.2.2-p.1.2)):=
    ((measurable_snd.fst).sub measurable_fst.fst).add (measurable_const.mul hT)
  exact (measurableSet_le hT.norm measurable_const).inter (measurableSet_le hX.norm measurable_const)

theorem projectionBox_mass_measurable (ν:Measure Plane)[IsFiniteMeasure ν](v S r:ℝ):
    Measurable (fun z=>ν.real (projectionBox v S r z)) :=by
  let f:Plane×Plane → ℝ:=({p:Plane×Plane|p.2∈projectionBox v S r p.1}:Set _).indicator (fun _=>1)
  have hf:Measurable f:=measurable_const.indicator (projectionBox_joint_measurable v S r)
  have hEq:(fun z=>ν.real (projectionBox v S r z))=fun z=>∫w,f (z,w)∂ν:=by
    funext z
    have heq:(fun w=>f (z,w))=(projectionBox v S r z).indicator (fun _=>1:Plane → ℝ):=by
      funext w
      rfl
    rw [heq,integral_indicator (projectionBox_measurable _ _ _ _),setIntegral_const]
    simp [Measure.real]
  rw [hEq]
  exact (hf.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

theorem projectionBadPoint_measurable (ν:Measure Plane)[IsFiniteMeasure ν](v S r B:ℝ)
    (E:Set Plane)(hE:MeasurableSet E):MeasurableSet (projectionBadPoint ν v S r B E):=
  hE.inter (measurableSet_lt measurable_const (projectionBox_mass_measurable ν v S r))

def projectionBadPairs {α:Type*}(F:Finset α)(μ:Measure Plane)(E:α → Set Plane)
    (v:α → ℝ)(S r B:ℝ)(z:Plane):Finset α:=
  F.filter (fun i=>z∈projectionBadPoint (μ.restrict (E i)) (v i) S r B (E i))

/-- Exact finite bad-pair count has integral equal to the sum of the
individual violating pair masses. -/
theorem projectionBadPairs_mass_identity {α:Type*}(F:Finset α)(μ:Measure Plane)[IsFiniteMeasure μ]
    (E:α → Set Plane)(hE:∀i∈F,MeasurableSet (E i))(v:α → ℝ)(S r B:ℝ):
    ∫z,((projectionBadPairs F μ E v S r B z).card:ℝ)∂μ =
      ∑i∈F,μ.real (projectionBadPoint (μ.restrict (E i)) (v i) S r B (E i)) :=by
  let A:=fun i=>projectionBadPoint (μ.restrict (E i)) (v i) S r B (E i)
  let f:=fun i:α=>(A i).indicator (fun _=>1:Plane → ℝ)
  have hm:∀i∈F,MeasurableSet (A i):=fun i hi=>projectionBadPoint_measurable _ _ _ _ _ _ (hE i hi)
  have hf:∀i∈F,Integrable (f i) μ:=fun i hi=>(integrable_const _).indicator (hm i hi)
  have hEq:(fun z=>((projectionBadPairs F μ E v S r B z).card:ℝ))=fun z=>∑i∈F,f i z:=by
    funext z
    simp [projectionBadPairs,f,A,Set.indicator,Finset.sum_filter]
  rw [hEq,integral_finsetSum _ hf]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_indicator (hm i hi),setIntegral_const]
  simp [Measure.real,A]

theorem projectionBadPairs_count_measurable {α:Type*}(F:Finset α)(μ:Measure Plane)[IsFiniteMeasure μ]
    (E:α → Set Plane)(hE:∀i∈F,MeasurableSet (E i))(v:α → ℝ)(S r B:ℝ):
    Measurable (fun z=>((projectionBadPairs F μ E v S r B z).card:ℝ)) :=by
  let A:=fun i=>projectionBadPoint (μ.restrict (E i)) (v i) S r B (E i)
  let f:=fun i:α=>(A i).indicator (fun _=>1:Plane → ℝ)
  have hm:∀i∈F,MeasurableSet (A i):=fun i hi=>projectionBadPoint_measurable _ _ _ _ _ _ (hE i hi)
  have hEq:(fun z=>((projectionBadPairs F μ E v S r B z).card:ℝ))=fun z=>∑i∈F,f i z:=by
    funext z
    simp [projectionBadPairs,f,A,Set.indicator,Finset.sum_filter]
  rw [hEq]
  exact Finset.measurable_fun_sum _ (fun i hi=>measurable_const.indicator (hm i hi))

end R532.CFJLZSelection
