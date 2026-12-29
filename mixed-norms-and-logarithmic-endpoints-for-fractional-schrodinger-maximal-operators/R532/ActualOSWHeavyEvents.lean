module
public import R532.ActualOSWStripNet

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def oswSection (G:Set (ℂ × ℂ))(T:Set ℂ)(x:ℂ):Set ℂ:={y|(x,y)∈G∧ y∈T}

theorem oswSection_mono {G G':Set (ℂ × ℂ)}{T T':Set ℂ}(hG:G⊆G')(hT:T⊆T')(x:ℂ):
    oswSection G T x⊆oswSection G' T' x:= fun y hy=>⟨hG hy.1,hT hy.2⟩

theorem oswSection_measurable {G:Set (ℂ × ℂ)}{T:Set ℂ}(hG:MeasurableSet G)(hT:MeasurableSet T)(x:ℂ):
    MeasurableSet (oswSection G T x):= (hG.preimage (measurable_const.prodMk measurable_id)).inter hT

theorem oswSection_mass_measurable (ν:Measure ℂ)[SFinite ν]
    {G:Set (ℂ × ℂ)}{T:Set ℂ}(hG:MeasurableSet G)(hT:MeasurableSet T):
    Measurable (fun x=>ν (oswSection G T x)):= by
  have hGT:MeasurableSet (G∩Prod.snd ⁻¹' T):= hG.inter (hT.preimage measurable_snd)
  exact measurable_measure_prodMk_left hGT

def oswHeavyStrip (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(v:Bool)(q:ℤ×ℤ):Set (ℂ × ℂ):=
  {p|p.1∈oswGridStrip n v q∧ p.2∈oswGridStrip n v q∧
    ENNReal.ofReal (K*(rwScale 2 n)^s)≤ν (oswSection G (oswGridStrip n v q) p.1)}

theorem oswHeavyStrip_measurable (ν:Measure ℂ)[SFinite ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ)(n:ℕ)(v:Bool)(q:ℤ×ℤ):
    MeasurableSet (oswHeavyStrip ν G K s n v q):= by
  unfold oswHeavyStrip
  exact ((oswGridStrip_measurable n v q).preimage measurable_fst).inter
    (((oswGridStrip_measurable n v q).preimage measurable_snd).inter
      (measurableSet_le measurable_const ((oswSection_mass_measurable ν hG (oswGridStrip_measurable n v q)).comp measurable_fst)))

def oswHeavyAt (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ):Set (ℂ × ℂ):=
  ⋃v:Bool,⋃q∈oswStripLabels n,oswHeavyStrip ν G K s n v q

def oswHeavy (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ):Set (ℂ × ℂ):=
  ⋃n:ℕ,oswHeavyAt ν G K s n

theorem oswHeavyAt_measurable (ν:Measure ℂ)[SFinite ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ)(n:ℕ):
    MeasurableSet (oswHeavyAt ν G K s n):= by
  unfold oswHeavyAt
  exact MeasurableSet.iUnion (fun v=> MeasurableSet.iUnion (fun q=> MeasurableSet.iUnion (fun _=> oswHeavyStrip_measurable ν hG K s n v q)))

theorem oswHeavy_measurable (ν:Measure ℂ)[SFinite ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ):
    MeasurableSet (oswHeavy ν G K s):= MeasurableSet.iUnion (oswHeavyAt_measurable ν hG K s)

/-- Actual thin-strip condition on both standard orientation charts
at every dyadic scale. A geometric conversion to physical radial
angular tubes is separate; no incidence growth conclusion is built in. -/
def oswChartThin (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ):Prop:=
  ∀x∈oswBox,∀n:ℕ,∀v:Bool,∀a b:ℝ,|a|≤1→|b|≤4→
    x∈oswStrip v a b (rwScale 2 n)→ν (oswSection G (oswStrip v a b (rwScale 2 n)) x)≤
      ENNReal.ofReal (K*(rwScale 2 n)^s)

/-- All truly heavy original physical strip sections are removed by
the measurable countable net union. The resulting actual set has
the improved strip inequality on every point, every scale and
every chart parameter, not merely almost everywhere. -/
theorem oswHeavy_remove_thin (ν:Measure ℂ)
    (G:Set (ℂ × ℂ))(hG:G⊆oswBox×ˢoswBox)(K s:ℝ):
    oswChartThin ν (G \ oswHeavy ν G K s) K s:= by
  intro x hx n v a b ha hb hxT
  obtain ⟨q,hq,hCover⟩:= oswStrip_grid_cover n v ha hb
  let T:= oswGridStrip n v q
  let S:= oswStrip v a b (rwScale 2 n)
  have hxQ:x∈T:= hCover ⟨hxT,hx⟩
  let τ:= ENNReal.ofReal (K*(rwScale 2 n)^s)
  by_cases hMass:τ≤ν (oswSection G T x)
  · have he:oswSection (G \ oswHeavy ν G K s) S x=∅:= by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyG:(x,y)∈G:= hy.1.1
      have hyT:y∈T:= hCover ⟨hy.2,(hG hyG).2⟩
      have hHeavy:(x,y)∈oswHeavyStrip ν G K s n v q:=⟨hxQ,hyT,hMass⟩
      exact hy.1.2 (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨hq,hHeavy⟩⟩⟩⟩)
    change ν (oswSection (G \ oswHeavy ν G K s) S x)≤τ
    rw [he,measure_empty]
    exact zero_le
  · have hSub:oswSection (G \ oswHeavy ν G K s) S x⊆oswSection G T x:= by
      intro y hy
      have hyG:(x,y)∈G:= hy.1.1
      exact ⟨hyG,hCover ⟨hy.2,(hG hyG).2⟩⟩
    exact (measure_mono hSub).trans (le_of_lt (lt_of_not_ge hMass))

/-- The first quantitative mass conclusion in the actual thin-tube
bootstrapping proof: if no measurable retained set has the improved
chart thin inequality with mass 1−5 epsilon, the actual measured
heavy-net intersection already has mass greater than epsilon. -/
theorem oswHeavy_mass (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(hBox:G⊆oswBox×ˢoswBox)(K s ε:ℝ)
    (hMass:1-2*ε≤(μ.prod ν).real G)
    (hNot:¬∃F:Set (ℂ × ℂ),MeasurableSet F∧ F⊆G∧1-5*ε≤(μ.prod ν).real F∧ oswChartThin ν F K s):
    3*ε<(μ.prod ν).real (G∩oswHeavy ν G K s):= by
  let U:= oswHeavy ν G K s
  let F:= G \ U
  have hF:MeasurableSet F:= hG.diff (oswHeavy_measurable ν hG K s)
  have hThin:oswChartThin ν F K s:= oswHeavy_remove_thin ν G hBox K s
  have hLow: (μ.prod ν).real F<1-5*ε:= lt_of_not_ge (fun h=> hNot ⟨F,hF,Set.diff_subset,h,hThin⟩)
  have hEq:F∪(G∩U)= G:= by ext p;simp only [F,Set.mem_union,Set.mem_diff,Set.mem_inter_iff];tauto
  have H: (μ.prod ν).real G≤(μ.prod ν).real F+(μ.prod ν).real (G∩U):= by
    calc
      _ = (μ.prod ν).real (F∪(G∩U)) := congrArg _ hEq.symm
      _ ≤ _ := measureReal_union_le _ _
  linarith

end
end R532
