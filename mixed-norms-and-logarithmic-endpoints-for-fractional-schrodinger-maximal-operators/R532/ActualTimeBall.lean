module
public import R532.TimeDeletion
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public section
namespace R532
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- The actual inverse image of a time interval, including atoms. -/
def actualTimeBall {X:Type*}(T:X→ℝ)(x:X)(r:ℝ):Set X:=
  {y|dist (T y) (T x)≤r}

def actualTimeMass {X:Type*}[MeasurableSpace X](ν:Measure X)(T:X→ℝ)(x:X)(r:ℝ):ℝ:=
  (ν (actualTimeBall T x r)).toReal

theorem actualTimeBall_measurable {X:Type*}[MeasurableSpace X]{T:X→ℝ}(hT:Measurable T)(x:X)(r:ℝ):
    MeasurableSet (actualTimeBall T x r):=measurableSet_le (hT.dist measurable_const) measurable_const

theorem actualTimeBall_nested {X:Type*}(T:X→ℝ)(x:X){r s:ℝ}(h:r≤s):
    actualTimeBall T x r ⊆ actualTimeBall T x s:=fun y hy=>(show dist (T y) (T x)≤r from hy).trans h

theorem actualTimeMass_mono {X:Type*}[MeasurableSpace X](ν:Measure X)[IsFiniteMeasure ν](T:X→ℝ)(x:X):
    Monotone (actualTimeMass ν T x):=by
  intro r s hrs
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (actualTimeBall_nested T x hrs))

theorem actualTimeMass_nonneg {X:Type*}[MeasurableSpace X](ν:Measure X)(T:X→ℝ)(x:X)(r:ℝ):
    0≤actualTimeMass ν T x r:=ENNReal.toReal_nonneg

theorem actualTimeMass_le_one {X:Type*}[MeasurableSpace X](ν:Measure X)[IsProbabilityMeasure ν](T:X→ℝ)(x:X)(r:ℝ):
    actualTimeMass ν T x r≤1:=by
  unfold actualTimeMass
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using measure_mono (μ:=ν) (subset_univ (actualTimeBall T x r)))

theorem actualTimeMass_measurable {X:Type*}[MeasurableSpace X](ν:Measure X)[IsFiniteMeasure ν]
    {T:X→ℝ}(hT:Measurable T)(r:ℝ):Measurable (fun x=>actualTimeMass ν T x r):=by
  let A:Set (X×X):={p|dist (T p.2) (T p.1)≤r}
  have hA:MeasurableSet A:=measurableSet_le ((hT.comp measurable_snd).dist (hT.comp measurable_fst)) measurable_const
  let K:=A.indicator (fun _:X×X=>(1:ℝ≥0∞))
  have hK:Measurable K:=measurable_const.indicator hA
  have hEq:∀x,(∫⁻y,K (x,y)∂ν)=ν (actualTimeBall T x r):=by
    intro x
    rw[←setLIntegral_one,←lintegral_indicator (actualTimeBall_measurable hT x r)]
    apply lintegral_congr;intro y
    change A.indicator (fun _=>(1:ℝ≥0∞)) (x,y)=(actualTimeBall T x r).indicator (fun _=>(1:ℝ≥0∞)) y
    rfl
  have hK':Measurable (Function.uncurry (fun x y=>K (x,y))):=hK
  have hU:Measurable (fun x=>∫⁻y,K (x,y)∂ν):=hK'.lintegral_prod_right
  have H:Measurable (fun x=>ν (actualTimeBall T x r)):=by
    convert hU using 1
    funext x; exact (hEq x).symm
  exact H.ennreal_toReal

def actualTimeDeleted {X:Type*}[MeasurableSpace X](ν:Measure X)(T:X→ℝ)(a b δ:ℝ):Set X:=
  {x|δ≤actualTimeMass ν T x b ∧ 2*actualTimeMass ν T x a≤actualTimeMass ν T x b}

theorem actualTimeDeleted_measurable {X:Type*}[MeasurableSpace X](ν:Measure X)[IsFiniteMeasure ν]
    {T:X→ℝ}(hT:Measurable T)(a b δ:ℝ):MeasurableSet (actualTimeDeleted ν T a b δ):=
  (measurableSet_le measurable_const (actualTimeMass_measurable ν hT b)).inter
    (measurableSet_le ((measurable_const : Measurable (fun _:X=>(2:ℝ))).mul (actualTimeMass_measurable ν hT a))
      (actualTimeMass_measurable ν hT b))

/-- Grid-free actual surviving row estimate. The two small balls are
contained in each large ball and disjoint. Heavy means mass at least δ. -/
theorem actualTime_surviving_row {X:Type*}[MeasurableSpace X](ν:Measure X)[IsProbabilityMeasure ν]
    {T:X→ℝ}(hT:Measurable T){a b low δ:ℝ}(ha:0≤a)(hab:a≤b)(halow:2*a<low)(hb:0≤b)(hδ:0<δ)
    {x:X}(hx:x∉actualTimeDeleted ν T a (2*b) δ):
    ν {y|low≤dist (T y) (T x) ∧ dist (T y) (T x)≤b ∧ y∉actualTimeDeleted ν T a (2*b) δ}≤ENNReal.ofReal δ:=by
  by_cases hLight:actualTimeMass ν T x b≤δ
  · have hSub:{y|low≤dist (T y) (T x) ∧ dist (T y) (T x)≤b ∧ y∉actualTimeDeleted ν T a (2*b) δ}⊆actualTimeBall T x b:=fun y hy=>hy.2.1
    refine (measure_mono hSub).trans ?_
    rw[←ENNReal.ofReal_toReal (measure_ne_top ν _)];exact ENNReal.ofReal_le_ofReal hLight
  · have hHeavy:δ<actualTimeMass ν T x b:=lt_of_not_ge hLight
    have hEmpty:{y|low≤dist (T y) (T x) ∧ dist (T y) (T x)≤b ∧ y∉actualTimeDeleted ν T a (2*b) δ}=∅:=by
      apply Set.eq_empty_iff_forall_notMem.2
      intro y hy
      have hxy:dist (T y) (T x)≤b:=hy.2.1
      have hxy':dist (T x) (T y)≤b:=by rwa[dist_comm]
      have hBx:actualTimeBall T x b⊆actualTimeBall T x (2*b):=actualTimeBall_nested T x (by linarith)
      have hBy:actualTimeBall T x b⊆actualTimeBall T y (2*b):=by
        intro w hw
        change dist (T w) (T y)≤2*b
        have hv:dist (T w) (T x)≤b:=hw
        exact (dist_triangle _ (T x) _).trans (by linarith)
      have hX:δ≤actualTimeMass ν T x (2*b):=hHeavy.le.trans (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hBx))
      have hY:δ≤actualTimeMass ν T y (2*b):=hHeavy.le.trans (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hBy))
      have hSurvX:actualTimeMass ν T x (2*b)<2*actualTimeMass ν T x a:=lt_of_not_ge (fun H=>hx ⟨hX,H⟩)
      have hSurvY:actualTimeMass ν T y (2*b)<2*actualTimeMass ν T y a:=lt_of_not_ge (fun H=>hy.2.2 ⟨hY,H⟩)
      have hDisj:Disjoint (actualTimeBall T x a) (actualTimeBall T y a):=by
        apply Set.disjoint_left.2
        intro w hwx hwy
        have h1:dist (T w) (T x)≤a:=hwx
        have h2:dist (T w) (T y)≤a:=hwy
        have h3:=dist_triangle (T y) (T w) (T x)
        rw[dist_comm (T y) (T w)] at h3
        linarith [hy.1]
      have hSubX:actualTimeBall T x a∪actualTimeBall T y a⊆actualTimeBall T x (2*b):=by
        apply union_subset
        · exact actualTimeBall_nested T x (by linarith)
        · intro w hw
          have hw':dist (T w) (T y)≤a:=hw
          change dist (T w) (T x)≤2*b
          exact (dist_triangle _ (T y) _).trans (by linarith)
      have hSubY:actualTimeBall T x a∪actualTimeBall T y a⊆actualTimeBall T y (2*b):=by
        apply union_subset
        · intro w hw
          have hw':dist (T w) (T x)≤a:=hw
          change dist (T w) (T y)≤2*b
          exact (dist_triangle _ (T x) _).trans (by linarith)
        · exact actualTimeBall_nested T y (by linarith)
      have hSum:(ν (actualTimeBall T x a∪actualTimeBall T y a)).toReal=actualTimeMass ν T x a+actualTimeMass ν T y a:=by
        rw[measure_union' hDisj (actualTimeBall_measurable hT x a),ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
        rfl
      have hSX:actualTimeMass ν T x a+actualTimeMass ν T y a≤actualTimeMass ν T x (2*b):=hSum.symm.le.trans (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hSubX))
      have hSY:actualTimeMass ν T x a+actualTimeMass ν T y a≤actualTimeMass ν T y (2*b):=hSum.symm.le.trans (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hSubY))
      linarith
    rw[hEmpty,measure_empty]
    exact bot_le

end
end R532
