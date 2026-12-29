module
public import R532.ActualOSWConcentratedEvents

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def oswAllCommonLabels (n:ℕ)(x y:ℂ):Finset (Bool × (ℤ × ℤ)):=
  (Finset.univ:Finset Bool).biUnion (fun v=>(oswCommonStripLabels n v x y).image (Prod.mk v))

theorem oswAllCommonLabels_mem (n:ℕ)(x y:ℂ)(q:Bool × (ℤ × ℤ)):
    q∈oswAllCommonLabels n x y ↔ q.2∈oswCommonStripLabels n q.1 x y:=by
  constructor
  · intro h
    obtain ⟨v,hv,hq⟩:=Finset.mem_biUnion.mp h
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hq
    rw [←he]
    exact hp
  · intro h
    exact Finset.mem_biUnion.mpr ⟨q.1,Finset.mem_univ _,Finset.mem_image.mpr ⟨q.2,h,rfl⟩⟩

theorem oswAllCommonLabels_card (n:ℕ)(x y:ℂ){κ:ℝ}(hκ:0<κ)
    (hSep:κ ≤ max |y.re-x.re| |y.im-x.im|):
    ((oswAllCommonLabels n x y).card:ℝ) ≤ 14*(24/κ+1):=by
  have he:∀v:Bool,κ ≤ max |(oswCoord v y).1-(oswCoord v x).1| |(oswCoord v y).2-(oswCoord v x).2|:=by
    intro v
    cases v
    · exact hSep
    · simpa only [oswCoord,if_true,max_comm] using hSep
  have hc:(oswAllCommonLabels n x y).card ≤  ∑ v:Bool,(oswCommonStripLabels n v x y).card:=by
    unfold oswAllCommonLabels
    exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun v _=>Finset.card_image_le))
  calc
    _  ≤  ∑ v:Bool,((oswCommonStripLabels n v x y).card:ℝ):=by exact_mod_cast hc
    _  ≤  ∑ _v:Bool,7*(24/κ+1):=Finset.sum_le_sum (fun v _=>oswCommonStripLabels_card n v x y hκ (he v))
    _ = _:=by simp [nsmul_eq_mul];ring

def oswConcentratedLabels (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a R:ℝ)(x:ℂ):
    Finset (Bool × (ℤ × ℤ)):=
  (oswPrunedLabels ν G K s n a x).filter (fun q=>oswConcentrated ν G K s n a R q x)

theorem oswConcentrated_row_mass (ν:Measure ℂ)[IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ)(n:ℕ)(a R:ℝ)(x:ℂ)
    {κ:ℝ}(hκ:0<κ)(hSep:∀y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|):
    ((oswConcentratedLabels ν G K s n a R x).card:ℝ)*(a/3) ≤ 
      14*(24/κ+1)*ν.real {y|(x,y)∈oswConcentratedAt ν G K s n a R}:=by
  classical
  let I:=oswConcentratedLabels ν G K s n a R x
  let Z:=oswPrunedAt ν G K s n a
  let U:Set ℂ:={y|(x,y)∈oswConcentratedAt ν G K s n a R}
  have hU:MeasurableSet U:=(oswConcentratedAt_measurable ν hG K s n a R).preimage
    (measurable_const.prodMk measurable_id)
  have hConc:∀q:Bool × (ℤ × ℤ),q∈I → ∃h:ℤ × ℤ,
      oswPrunedMass ν G K s n a q x/3 ≤ oswConcentrationMass ν G K s n a R q h x:=
    fun q hq=>(Finset.mem_filter.mp hq).2
  choose h hWitness using hConc
  let S:Bool × (ℤ × ℤ) → Set ℂ:=fun q=>if hq:q∈I then
    oswSection Z (oswGridStrip n q.1 q.2∩ball (oswGridCenter R (h q hq)) (3*R)) x else ∅
  have hS(q:Bool × (ℤ × ℤ))(hq:q∈I):MeasurableSet (S q):=by
    rw [show S q=oswSection Z (oswGridStrip n q.1 q.2∩ball (oswGridCenter R (h q hq)) (3*R)) x by simp [S,hq]]
    exact oswSection_measurable (oswPrunedAt_measurable ν hG K s n a)
      ((oswGridStrip_measurable _ _ _).inter measurableSet_ball) x
  have hMass(q:Bool × (ℤ × ℤ))(hq:q∈I):a ≤ oswPrunedMass ν G K s n a q x:=
    oswPrunedAt_row_exact ν G K s n a x q (Finset.mem_filter.mp hq).1
  have hSm(q:Bool × (ℤ × ℤ))(hq:q∈I):a/3 ≤ ν.real (S q):=by
    have hw:=hWitness q hq
    have hM:=hMass q hq
    have hEq:ν.real (S q)=oswConcentrationMass ν G K s n a R q (h q hq) x:=by simp [S,hq,oswConcentrationMass,Z]
    rw [hEq]
    linarith only [hw,hM]
  have hLabel(q:Bool × (ℤ × ℤ))(hq:q∈I):q.2∈oswHeavyLabels ν G K s n q.1 x:=
    (oswAllHeavyLabels_mem ν G K s n x q).1 (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hSub(q:Bool × (ℤ × ℤ))(hq:q∈I):S q ⊆ U:=by
    intro y hy
    have hL:=Finset.mem_filter.mp (hLabel q hq)
    have hy':y∈oswSection Z (oswGridStrip n q.1 q.2∩ball (oswGridCenter R (h q hq)) (3*R)) x:=by simpa [S,hq] using hy
    exact Set.mem_iUnion.mpr ⟨q.1,Set.mem_iUnion.mpr ⟨q.2,Set.mem_iUnion.mpr ⟨hL.1,
      Set.mem_iUnion.mpr ⟨h q hq,⟨hy'.1,hL.2.1,hy'.2.1,hL.2.2⟩,hMass q hq,hWitness q hq,hy'.2.2⟩⟩⟩⟩
  have hO(y:ℂ):((I.filter fun q=>y∈S q).card:ℝ) ≤ 14*(24/κ+1):=by
    by_cases hXY:(x,y)∈G
    · have hsub:I.filter (fun q=> y∈S q) ⊆ oswAllCommonLabels n x y:=by
        intro q hq
        have hh:=Finset.mem_filter.mp hq
        have hL:=Finset.mem_filter.mp (hLabel q hh.1)
        have hy':y∈oswSection Z (oswGridStrip n q.1 q.2∩ball (oswGridCenter R (h q hh.1)) (3*R)) x:=by simpa [S,hh.1] using hh.2
        exact (oswAllCommonLabels_mem n x y q).2 (Finset.mem_filter.mpr ⟨hL.1,hL.2.1,hy'.2.1⟩)
      exact (by exact_mod_cast Finset.card_le_card hsub :
        ((I.filter (fun q=>y∈S q)).card:ℝ) ≤ ((oswAllCommonLabels n x y).card:ℝ)).trans
          (oswAllCommonLabels_card n x y hκ (hSep y hXY))
    · have he:I.filter (fun q=>y∈S q)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        have hh:=Finset.mem_filter.mp hq
        have hyU:=hSub q hh.1 hh.2
        exact hXY (oswPrunedAt_subset ν G K s n a (oswConcentratedAt_subset ν G K s n a R hyU)).1
      rw [he,Finset.card_empty,Nat.cast_zero];positivity
  calc
    _ = ∑ _q ∈ I,a/3:=by simp [I,nsmul_eq_mul]
    _  ≤  ∑ q ∈ I,ν.real (S q):=Finset.sum_le_sum hSm
    _  ≤  _:=oswMeasured_overlap_within ν I S U hU hS hSub _ (by
      filter_upwards [] with y
      convert hO y using 1 <;> congr 1 <;> congr 1 <;> (ext q;simp only [Finset.mem_filter]))

end
end R532
