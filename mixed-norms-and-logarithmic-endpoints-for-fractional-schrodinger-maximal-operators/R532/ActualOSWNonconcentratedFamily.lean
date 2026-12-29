module
public import R532.ActualOSWPointSelection

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def oswNonconcentratedLabels (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a R:ℝ)(x:ℂ)(v:Bool):Finset (ℤ × ℤ):=
  (oswStripLabels n).filter (fun q=>(v,q)∈oswPrunedLabels ν G K s n a x∧
    ¬oswConcentrated ν G K s n a R (v,q) x)

theorem oswNonconcentrated_choice (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a R:ℝ)(x:ℂ)
    (hx:x∉oswMajorityConcentrated ν G K s n a R):
    ∃v:Bool,(oswPrunedLabels ν G K s n a x).card ≤ 4*(oswNonconcentratedLabels ν G K s n a R x v).card:=by
  let J:=oswPrunedLabels ν G K s n a x
  let C:=oswConcentratedLabels ν G K s n a R x
  let N:=J.filter (fun q=>¬oswConcentrated ν G K s n a R q x)
  let F:Bool → Finset (ℤ × ℤ):=oswNonconcentratedLabels ν G K s n a R x
  have hCnot:¬J.card ≤ 2*C.card:=hx
  have hCard:C.card+N.card=J.card:=Finset.card_filter_add_card_filter_not _
  have hJ:J.card ≤ 2*N.card:=by omega
  have hI:N ⊆ (Finset.univ:Finset Bool).biUnion (fun v=>(F v).image (Prod.mk v)):=by
    intro q hq
    have hh:=Finset.mem_filter.mp hq
    have hL:=Finset.mem_product.mp (oswPrunedLabels_sub ν G K s n a x hh.1)
    exact Finset.mem_biUnion.mpr ⟨q.1,Finset.mem_univ _,Finset.mem_image.mpr ⟨q.2,
      Finset.mem_filter.mpr ⟨hL.2,hh.1,hh.2⟩,rfl⟩⟩
  have hBound:N.card ≤ (F false).card+(F true).card:=by
    refine ((Finset.card_le_card hI).trans (Finset.card_biUnion_le)).trans ?_
    have HH:=Finset.sum_le_sum (s:=(Finset.univ:Finset Bool)) (fun v _=>(Finset.card_image_le (f:=Prod.mk v) (s:=F v)))
    have hU:(Finset.univ:Finset Bool)={false,true}:=by decide
    have he:∑ v:Bool,(F v).card=(F false).card+(F true).card:=by rw [hU];simp
    exact HH.trans_eq he
  by_cases h:(F false).card ≤ (F true).card
  · exact ⟨true,by change J.card ≤ 4*(F true).card;omega⟩
  · exact ⟨false,by change J.card ≤ 4*(F false).card;omega⟩

/-- One common chart on at least half the true selected finite
point set, preserving one fourth of every original pruned row. -/
theorem oswNonconcentrated_common_chart (ν:Measure ℂ)(G:Set (ℂ × ℂ))(K s:ℝ)(n:ℕ)(a R:ℝ)(P:Finset ℂ)
    (hP:∀x∈P,x∉oswMajorityConcentrated ν G K s n a R):
    ∃v:Bool,∃Q:Finset ℂ,Q ⊆ P∧P.card ≤ 2*Q.card∧
      ∀x∈Q,(oswPrunedLabels ν G K s n a x).card ≤ 4*(oswNonconcentratedLabels ν G K s n a R x v).card:=by
  let F:Bool → Finset ℂ:=fun v=>P.filter (fun x=>(oswPrunedLabels ν G K s n a x).card ≤ 4*(oswNonconcentratedLabels ν G K s n a R x v).card)
  have hCov:P ⊆ F false∪F true:=by
    intro x hx
    obtain ⟨v,hv⟩:=oswNonconcentrated_choice ν G K s n a R x (hP x hx)
    cases v
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx,hv⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,hv⟩))
  have hCard:P.card ≤ (F false).card+(F true).card:=(Finset.card_le_card hCov).trans (Finset.card_union_le _ _)
  by_cases h:(F false).card ≤ (F true).card
  · exact ⟨true,F true,Finset.filter_subset _ _,by omega,fun x hx=>(Finset.mem_filter.mp hx).2⟩
  · exact ⟨false,F false,Finset.filter_subset _ _,by omega,fun x hx=>(Finset.mem_filter.mp hx).2⟩

theorem oswNonconcentrated_union_upper (ν:Measure ℂ)[IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(K s:ℝ)(n:ℕ){a R:ℝ}(ha:0 ≤ a)(hR:0<R)
    (v:Bool)(P:Finset ℂ):
    (((P.biUnion (fun x=>oswNonconcentratedLabels ν G K s n a R x v)).card:ℝ)*((2/3:ℝ)*a^2)) ≤ 7*(48/R+1):=by
  let I:=P.biUnion (fun x=>oswNonconcentratedLabels ν G K s n a R x v)
  have hW:∀q∈I,∃x∈P,q∈oswNonconcentratedLabels ν G K s n a R x v:=fun q hq=>Finset.mem_biUnion.mp hq
  choose X hXP hX using hW
  let S:ℤ × ℤ → Set ℂ:=fun q=>if hq:q∈I then
    oswSection (oswPrunedAt ν G K s n a) (oswGridStrip n v q) (X q hq) else ∅
  have hI:I ⊆ oswStripLabels n:=by intro q hq;exact (Finset.mem_filter.mp (hX q hq)).1
  apply oswTwoEnds_count ν n v I hI S
  · intro q hq
    simpa [S,hq] using oswSection_measurable (oswPrunedAt_measurable ν hG K s n a) (oswGridStrip_measurable n v q) (X q hq)
  · intro q hq y hy
    have hy':y∈oswSection (oswPrunedAt ν G K s n a) (oswGridStrip n v q) (X q hq):=by simpa [S,hq] using hy
    exact hy'.2
  · exact hR
  · exact ha
  · intro q hq
    simpa [S,hq] using oswPrunedAt_row_exact ν G K s n a (X q hq) (v,q) (Finset.mem_filter.mp (hX q hq)).2.1
  · intro q hq z
    have hh:=oswNonconcentrated_all_balls ν G K s n a hR (v,q) (X q hq) (Finset.mem_filter.mp (hX q hq)).2.2 z
    simpa [S,hq,oswPrunedMass] using hh

end
end R532
