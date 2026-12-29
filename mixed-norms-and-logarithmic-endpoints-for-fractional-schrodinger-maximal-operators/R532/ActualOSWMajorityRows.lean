module
public import R532.ActualOSWAnnularGlobalBound

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem oswFinite_count_measurable {X ι:Type*}[MeasurableSpace X]
    (I:Finset ι)(F:X → Finset ι)(hSub:∀x,F x ⊆ I)
    (hMeas:∀q∈I,MeasurableSet {x|q∈F x}):
    Measurable (fun x=>(F x).card):=by
  classical
  let f:ι → X → ℕ:=fun q=>{x|q∈F x}.indicator (fun _=>1)
  have he:(fun x=>(F x).card)=(fun x=>∑q∈I,f q x):=by
    funext x
    have hFilt:I.filter (fun q=>q∈F x)=F x:=by
      ext q
      exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨hSub x h,h⟩⟩
    calc
      _ = (I.filter (fun q=>q∈F x)).card:=congrArg Finset.card hFilt.symm
      _ = _:=by rw [Finset.card_eq_sum_ones,Finset.sum_filter];simp only [f,Set.indicator_apply,Set.mem_setOf_eq]
  rw [he]
  exact Finset.measurable_sum I (fun q hq=>measurable_const.indicator (hMeas q hq))

theorem oswPrunedLabels_member_measurable (ν:Measure ℂ)[SFinite ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ)(n:ℕ)(a:ℝ)(q:Bool × (ℤ × ℤ)):
    MeasurableSet {x|q∈oswPrunedLabels ν G K s n a x}:=by
  let T:=oswGridStrip n q.1 q.2
  have hT:=oswGridStrip_measurable n q.1 q.2
  have hH:=oswH_measurable ν hG K s n
  have he:{x|q∈oswPrunedLabels ν G K s n a x}=
      {x|q.2∈oswStripLabels n}∩T∩
      {x|ENNReal.ofReal (K*(rwScale 2 n)^s) ≤ ν (oswSection G T x)}∩
      {x|a ≤ ν.real (oswSection (oswH ν G K s n) T x)}:=by
    ext x
    simp only [oswPrunedLabels,Set.mem_setOf_eq,Finset.mem_filter,oswAllHeavyLabels_mem,oswHeavyLabels,Set.mem_inter_iff]
    tauto
  rw [he]
  have hQ:MeasurableSet {x:ℂ|q.2∈oswStripLabels n}:=by by_cases hh:q.2∈oswStripLabels n <;> simp [hh]
  exact ((hQ.inter hT).inter
    (measurableSet_le measurable_const (oswSection_mass_measurable ν hG hT))).inter
      (measurableSet_le measurable_const ((oswSection_mass_measurable ν hH hT).ennreal_toReal))

theorem oswPrunedLabels_sub (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a:ℝ)(x:ℂ):
    oswPrunedLabels ν G K s n a x ⊆ (Finset.univ:Finset Bool)×ˢoswStripLabels n:=by
  intro q hq
  have hh:=Finset.mem_filter.mp ((oswAllHeavyLabels_mem ν G K s n x q).1 (Finset.mem_filter.mp hq).1)
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,hh.1⟩

theorem oswPrunedLabels_card_measurable (ν:Measure ℂ)[SFinite ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ)(n:ℕ)(a:ℝ):
    Measurable (fun x=>(oswPrunedLabels ν G K s n a x).card):=
  oswFinite_count_measurable _ _ (oswPrunedLabels_sub ν G K s n a)
    (fun q _=>oswPrunedLabels_member_measurable ν hG K s n a q)

theorem oswConcentratedLabels_card_measurable (ν:Measure ℂ)[SFinite ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ)(n:ℕ)(a R:ℝ):
    Measurable (fun x=>(oswConcentratedLabels ν G K s n a R x).card):=by
  apply oswFinite_count_measurable ((Finset.univ:Finset Bool)×ˢoswStripLabels n)
  · intro x
    exact (Finset.filter_subset _ _).trans (oswPrunedLabels_sub ν G K s n a x)
  · intro q hq
    rw [show {x|q∈oswConcentratedLabels ν G K s n a R x}={x|q∈oswPrunedLabels ν G K s n a x}∩{x|oswConcentrated ν G K s n a R q x} by ext x; simp [oswConcentratedLabels]]
    exact (oswPrunedLabels_member_measurable ν hG K s n a q).inter (oswConcentrated_measurable ν hG K s n a R q)

def oswMajorityConcentrated (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a R:ℝ):Set ℂ:=
  {x|(oswPrunedLabels ν G K s n a x).card ≤ 2*(oswConcentratedLabels ν G K s n a R x).card}

theorem oswMajorityConcentrated_measurable (ν:Measure ℂ)[SFinite ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ)(n:ℕ)(a R:ℝ):
    MeasurableSet (oswMajorityConcentrated ν G K s n a R):=
  measurableSet_le (oswPrunedLabels_card_measurable ν hG K s n a)
    (measurable_const.mul (oswConcentratedLabels_card_measurable ν hG K s n a R))

theorem oswMajority_dichotomy (μ:Measure ℂ)[IsProbabilityMeasure μ]
    (A B:Set ℂ):μ.real A/2 ≤ μ.real (A∩B)∨μ.real A/2 ≤ μ.real (A \ B):=by
  have he:A=(A∩B)∪(A \ B):=by ext x;simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff];tauto
  have H:μ.real A ≤ μ.real (A∩B)+μ.real (A \ B):=calc
    _ = μ.real ((A∩B)∪(A \ B)):=congrArg _ he
    _  ≤  _:=measureReal_union_le _ _
  by_contra! hh
  linarith only [H,hh.1,hh.2]

/-- General exact lower bound for Borel pair events on a set
of first-variable rows of actual positive retained mass. -/
theorem oswMeasured_row_lower (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {H:Set (ℂ × ℂ)}(hH:MeasurableSet H){A:Set ℂ}(hA:MeasurableSet A)
    {b:ℝ}(hb:0 ≤ b)(hRow:∀x∈A,b ≤ ν.real {y|(x,y)∈H}):
    b*μ.real A ≤ (μ.prod ν).real H:=by
  have hF(x:ℂ):A.indicator (fun _=>ENNReal.ofReal b) x ≤ ν (Prod.mk x ⁻¹' H):=by
    by_cases hx:x∈A
    · rw [Set.indicator_of_mem hx]
      have HH:=ENNReal.ofReal_le_ofReal (hRow x hx)
      change ENNReal.ofReal b≤ν {y|(x,y)∈H}
      simpa only [Measure.real,ENNReal.ofReal_toReal (measure_lt_top _ _).ne] using HH
    · rw [Set.indicator_of_notMem hx];exact zero_le
  have hInt:ENNReal.ofReal b*μ A ≤ (μ.prod ν) H:=by
    rw [Measure.prod_apply hH,←lintegral_indicator_const hA]
    exact lintegral_mono hF
  have H:=ENNReal.toReal_mono (measure_lt_top _ _).ne hInt
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb] at H
  exact H

end
end R532
