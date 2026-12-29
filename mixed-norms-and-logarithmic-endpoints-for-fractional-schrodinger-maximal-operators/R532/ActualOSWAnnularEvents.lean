module
public import R532.ActualOSWAnnularPigeonhole

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem oswAnnularMass_measurable (ν:Measure ℂ)[SFinite ν]
    {T:Set ℂ}(hT:MeasurableSet T)(r:ℝ):
    Measurable (fun y=>ν.real (T∩oswAnnulus y r)):=by
  have hE:MeasurableSet {p:ℂ × ℂ|p.2∈T∧r ≤ dist p.2 p.1∧dist p.2 p.1<2*r}:=
    (hT.preimage measurable_snd).inter
      ((measurableSet_le measurable_const (measurable_snd.dist measurable_fst)).inter
       (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const))
  exact (measurable_measure_prodMk_left hE).ennreal_toReal

def oswAnnularAt (ν:Measure ℂ)(H:Set (ℂ × ℂ))(n:ℕ)(r m:ℝ):Set (ℂ × ℂ):=
  ⋃v:Bool,⋃q∈oswStripLabels n,
    H∩{p|p.1∈oswGridStrip n v q∧p.2∈oswGridStrip n v q∧
      m ≤ ν.real (oswGridStrip n v q∩oswAnnulus p.2 r)}

theorem oswAnnularAt_measurable (ν:Measure ℂ)[SFinite ν]
    {H:Set (ℂ × ℂ)}(hH:MeasurableSet H)(n:ℕ)(r m:ℝ):MeasurableSet (oswAnnularAt ν H n r m):=by
  unfold oswAnnularAt
  apply MeasurableSet.iUnion;intro v
  apply MeasurableSet.iUnion;intro q
  apply MeasurableSet.iUnion;intro hq
  have hT:=oswGridStrip_measurable n v q
  exact hH.inter ((hT.preimage measurable_fst).inter
    ((hT.preimage measurable_snd).inter
      (measurableSet_le measurable_const ((oswAnnularMass_measurable ν hT r).comp measurable_snd))))

theorem oswAnnularAt_subset (ν:Measure ℂ)(H:Set (ℂ × ℂ))(n:ℕ)(r m:ℝ):
    oswAnnularAt ν H n r m ⊆ H:=by
  intro p hp
  obtain ⟨v,hv⟩:=Set.mem_iUnion.mp hp
  obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hv
  obtain ⟨hqL,hh⟩:=Set.mem_iUnion.mp hq
  exact hh.1

/-- Actual Borel annular scale pigeonhole on the entire product
law, not an arbitrary pointwise chosen annulus map. -/
theorem oswConcentrated_global_annulus (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a R:ℝ){r e:ℝ}(hr:0<r)(M:ℕ)(hM:0<M)
    (hrR:6*R ≤ (2:ℝ)^M*r)(hSmall:∀y:ℂ,ν.real (ball y r) ≤ e):
    ∃j∈Finset.range M,
      (μ.prod ν).real (oswConcentratedAt ν G K s n a R)/(M:ℝ) ≤ 
      (μ.prod ν).real (oswAnnularAt ν (oswConcentratedAt ν G K s n a R) n ((2:ℝ)^j*r) ((a/3-e)/(M:ℝ))):=by
  let H:=oswConcentratedAt ν G K s n a R
  let m:ℝ:=(a/3-e)/(M:ℝ)
  let S:ℕ → Set (ℂ × ℂ):=fun j=>oswAnnularAt ν H n ((2:ℝ)^j*r) m
  have hCov:H ⊆ ⋃j∈Finset.range M,S j:=by
    intro p hp
    obtain ⟨v,q,hq,j,hj,hx,hy,hMass⟩:=oswConcentratedAt_annulus ν G K s n a R hp hr M hM hrR (hSmall p.2)
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,
      Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨hq,hp,hx,hy,hMass⟩⟩⟩⟩⟩
  have hSum:(μ.prod ν).real H ≤ ∑j∈Finset.range M,(μ.prod ν).real (S j):=
    (measureReal_mono hCov (measure_lt_top (μ.prod ν) _).ne).trans (measureReal_biUnion_finset_le _ _)
  let b:ℝ:=(μ.prod ν).real H/(M:ℝ)
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  by_contra hn
  push_neg at hn
  have hAll:∀j∈Finset.range M,(μ.prod ν).real (S j)<b:=by exact hn
  have hNE:(Finset.range M).Nonempty:=⟨0,Finset.mem_range.mpr hM⟩
  have hSum':(∑j∈Finset.range M,(μ.prod ν).real (S j))<∑_j∈Finset.range M,b:=
    Finset.sum_lt_sum_of_nonempty hNE hAll
  have hEq:(∑_j∈Finset.range M,b)=(μ.prod ν).real H:=by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,b]
    field_simp
  rw [hEq] at hSum'
  linarith

theorem oswAnnularAt_row_cover (ν:Measure ℂ)(H:Set (ℂ × ℂ))(n:ℕ)(r m:ℝ)(y:ℂ):
    ∀x,(x,y)∈oswAnnularAt ν H n r m → 
      ∃v:Bool,∃q∈oswStripLabels n,x∈oswGridStrip n v q∧y∈oswGridStrip n v q∧
      m ≤ ν.real (oswGridStrip n v q∩oswAnnulus y r):=by
  intro x hx
  obtain ⟨v,hv⟩:=Set.mem_iUnion.mp hx
  obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hv
  obtain ⟨hqL,hh⟩:=Set.mem_iUnion.mp hq
  exact ⟨v,q,hqL,hh.2.1,hh.2.2.1,hh.2.2.2⟩

end
end R532
