module
public import R532.ActualOSWTwoEndsPairs

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def oswH (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ):Set (ℂ × ℂ):=
  G∩oswHeavyAt ν G K s n

def oswPrunedLabels (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a:ℝ)(x:ℂ):Finset (Bool × (ℤ × ℤ)):=
  (oswAllHeavyLabels ν G K s n x).filter (fun q=>
    a ≤ ν.real (oswSection (oswH ν G K s n) (oswGridStrip n q.1 q.2) x))

def oswPrunedAt (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a:ℝ):Set (ℂ × ℂ):=
  ⋃v:Bool,⋃q∈oswStripLabels n,
    oswH ν G K s n∩oswHeavyStrip ν G K s n v q∩
      {p | a ≤ ν.real (oswSection (oswH ν G K s n) (oswGridStrip n v q) p.1)}

theorem oswH_measurable (ν:Measure ℂ)[SFinite ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ)(n:ℕ):MeasurableSet (oswH ν G K s n):=
  hG.inter (oswHeavyAt_measurable ν hG K s n)

theorem oswPrunedAt_measurable (ν:Measure ℂ)[SFinite ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ)(n:ℕ)(a:ℝ):
    MeasurableSet (oswPrunedAt ν G K s n a):=by
  unfold oswPrunedAt
  apply MeasurableSet.iUnion;intro v
  apply MeasurableSet.iUnion;intro q
  apply MeasurableSet.iUnion;intro hq
  refine ((oswH_measurable ν hG K s n).inter (oswHeavyStrip_measurable ν hG K s n v q)).inter ?_
  exact measurableSet_le measurable_const
    (((oswSection_mass_measurable ν (oswH_measurable ν hG K s n) (oswGridStrip_measurable n v q)).ennreal_toReal).comp measurable_fst)

theorem oswPrunedAt_subset (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a:ℝ):
    oswPrunedAt ν G K s n a ⊆ oswH ν G K s n:=by
  intro p hp
  obtain ⟨v,hv⟩:=Set.mem_iUnion.mp hp
  obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hv
  obtain ⟨hqL,hh⟩:=Set.mem_iUnion.mp hq
  exact hh.1.1

theorem oswPrunedAt_section (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a:ℝ)(x:ℂ):
    {y| (x,y)∈oswPrunedAt ν G K s n a}=
    ⋃q∈oswPrunedLabels ν G K s n a x,oswSection (oswH ν G K s n) (oswGridStrip n q.1 q.2) x:=by
  ext y
  constructor
  · intro hy
    obtain ⟨v,hv⟩:=Set.mem_iUnion.mp hy
    obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hv
    obtain ⟨hqL,hh⟩:=Set.mem_iUnion.mp hq
    have hLabel:q∈oswHeavyLabels ν G K s n v x:=Finset.mem_filter.mpr ⟨hqL,hh.1.2.1,hh.1.2.2.2⟩
    exact Set.mem_iUnion.mpr ⟨(v,q),Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
      ⟨(oswAllHeavyLabels_mem ν G K s n x (v,q)).2 hLabel,hh.2⟩,hh.1.1,hh.1.2.2.1⟩⟩
  · intro hy
    obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hy
    obtain ⟨hqI,hh⟩:=Set.mem_iUnion.mp hq
    have hI:=Finset.mem_filter.mp hqI
    have hL:=Finset.mem_filter.mp ((oswAllHeavyLabels_mem ν G K s n x q).1 hI.1)
    exact Set.mem_iUnion.mpr ⟨q.1,Set.mem_iUnion.mpr ⟨q.2,Set.mem_iUnion.mpr
      ⟨hL.1,⟨hh.1,hL.2.1,hh.2,hL.2.2⟩,hI.2⟩⟩⟩

theorem oswPrunedAt_row_loss (ν:Measure ℂ)[IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(K s:ℝ)(n:ℕ){a:ℝ}(ha:0 ≤ a)(x:ℂ):
    ν.real {y|(x,y)∈oswH ν G K s n}-
      ((oswAllHeavyLabels ν G K s n x).card:ℝ)*a  ≤ 
      ν.real {y|(x,y)∈oswPrunedAt ν G K s n a}:=by
  let H:Set ℂ:={y|(x,y)∈oswH ν G K s n}
  let Y:Set ℂ:={y|(x,y)∈oswPrunedAt ν G K s n a}
  let I:=oswAllHeavyLabels ν G K s n x
  let S:Bool × (ℤ × ℤ) → Set ℂ:=fun q=>oswSection (oswH ν G K s n) (oswGridStrip n q.1 q.2) x
  let B:=I.filter (fun q=> ¬a ≤ ν.real (S q))
  have hCov:H ⊆ Y∪⋃q∈B,S q:=by
    intro y hy
    have hHH: y∈⋃q∈I,oswSection G (oswGridStrip n q.1 q.2) x:=
      (oswAllHeavyLabels_rowCover ν G K s n x) ▸ hy
    obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hHH
    obtain ⟨hqI,hqy⟩:=Set.mem_iUnion.mp hq
    have hS:y∈S q:=⟨hy,hqy.2⟩
    by_cases hV:a ≤ ν.real (S q)
    · refine Or.inl ?_
      change y∈{y|(x,y)∈oswPrunedAt ν G K s n a}
      rw [oswPrunedAt_section]
      exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hqI,hV⟩,hS⟩⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hqI,hV⟩,hS⟩⟩)
  have hB:B ⊆ I:=Finset.filter_subset _ _
  have hLoss:ν.real (⋃q∈B,S q) ≤ (I.card:ℝ)*a:=by
    calc
      _  ≤  ∑q∈B,ν.real (S q):=measureReal_biUnion_finset_le _ _
      _  ≤  ∑_q∈B,a:=Finset.sum_le_sum (fun q hq=>(lt_of_not_ge (Finset.mem_filter.mp hq).2).le)
      _ = (B.card:ℝ)*a:=by simp [nsmul_eq_mul]
      _  ≤  _:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hB) ha
  have hTotal:ν.real H ≤ ν.real Y+(I.card:ℝ)*a:=
    (measureReal_mono hCov).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hLoss))
  linarith

theorem oswPrunedAt_row_exact (ν:Measure ℂ)
    (G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a:ℝ)(x:ℂ)
    (q:Bool × (ℤ × ℤ))(hq:q∈oswPrunedLabels ν G K s n a x):
    a ≤ ν.real (oswSection (oswPrunedAt ν G K s n a) (oswGridStrip n q.1 q.2) x):=by
  have he:oswSection (oswPrunedAt ν G K s n a) (oswGridStrip n q.1 q.2) x=
      oswSection (oswH ν G K s n) (oswGridStrip n q.1 q.2) x:=by
    apply Set.Subset.antisymm
    · exact oswSection_mono (oswPrunedAt_subset _ _ _ _ _ _) (Set.Subset.rfl) _
    · intro y hy
      have hY:y∈{y|(x,y)∈oswPrunedAt ν G K s n a}:=by
        rw [oswPrunedAt_section]
        exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨hq,hy⟩⟩
      exact ⟨hY,hy.2⟩
  rw [he]
  exact (Finset.mem_filter.mp hq).2

end
end R532
