module
public import R604.ActualConflictBinomial

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

def adjacentSegmentRoster {α:Type*}[DecidableEq α](L:ℕ)(U:Finset α)(A:ℕ→Finset α)(r:ℕ→α→ℕ):Finset (AdjacentSegment α):=
  (((Finset.range (L+1)).product (Finset.range (L+1))).product (U.product U)).image
    (fun p=>AdjacentSegment.mk p.1.1 p.1.2 p.2) |>.filter (IsAdjacentSegment L A r)

theorem adjacentSegmentRoster_mem {α:Type*}[DecidableEq α]{L:ℕ}{U:Finset α}{A:ℕ→Finset α}{r:ℕ→α→ℕ}
    (hU:∀j≤L,A j⊆U)(S:AdjacentSegment α):
    S∈adjacentSegmentRoster L U A r↔IsAdjacentSegment L A r S:=by
  constructor
  · exact fun h=>(Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ?_,h⟩
    have hl:S.l≤L:=h.1.trans h.2.1
    have H:=h.2.2.1 S.l (Finset.mem_Icc.mpr ⟨le_rfl,h.1⟩)
    have hE:S.edge∈U.product U:=by
      rcases he:S.edge with ⟨a,b⟩
      rw [he] at H
      exact Finset.mem_product.mpr ⟨hU S.l hl (adjacentPairs_mem.mp H).1,hU S.l hl (adjacentPairs_mem.mp H).2.1⟩
    exact ⟨((S.l,S.u),S.edge),Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.1)⟩,hE⟩,by cases S;rfl⟩

/-- Generic finite double-count of retained segment witnesses.
The weights may be true conflict probabilities raised to any
positive power. No probabilistic bound is assumed here. -/
theorem conflict_half_average {β γ:Type*}[DecidableEq β][DecidableEq γ]
    (R:Finset β)(hR:16≤R.card)(C:Finset γ)(D:Finset β→Finset γ)
    (w:γ→ℝ≥0∞)(W:γ→Finset β)(hW:∀c∈C,W c⊆R∧(W c).card≤4)
    (good:Finset β→γ→Prop)
    (hRet:∀c∈C,∀H∈R.powersetCard (R.card/2),W c⊆H→c∈D H∧good H c):
    ((R.powersetCard (R.card/2)).card:ℝ≥0∞)*(∑c∈C,w c)≤
      256*∑H∈R.powersetCard (R.card/2),∑c∈D H,if good H c then w c else 0:=by
  let P:=R.powersetCard (R.card/2)
  have Hc:∀c∈C,(P.card:ℝ≥0∞)*w c≤256*(∑H∈P,if W c⊆H then w c else 0):=by
    intro c hc
    have H:=conflict_half_retention R (W c) hR (hW c hc).1 (hW c hc).2
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have H':(P.card:ℝ≥0∞)≤256*((P.filter (fun H=>W c⊆H)).card:ℝ≥0∞):=by exact_mod_cast H
    exact (mul_le_mul' H' le_rfl).trans_eq (by ac_rfl)
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum Hc).trans
  rw [←Finset.mul_sum,Finset.sum_comm]
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum
  intro H hH
  let F:=C.filter (fun c=>W c⊆H)
  have hFD:F⊆D H:=fun c hc=>(hRet c (Finset.mem_filter.mp hc).1 H hH (Finset.mem_filter.mp hc).2).1
  rw [←Finset.sum_filter]
  calc
    _=∑c∈F,if good H c then w c else 0:=by
      apply Finset.sum_congr rfl
      intro c hc
      rw [if_pos (hRet c (Finset.mem_filter.mp hc).1 H hH (Finset.mem_filter.mp hc).2).2]
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hFD (fun _ _ _=>zero_le)

set_option maxHeartbeats 700000 in
/-- Exact actual old-sample, whole-object finite average for segment
survival. A dropped object has no mark strictly between the original
endpoint ranks on any column of the string, by original adjacency. -/
theorem actual_conflict_segment_half_average {α β:Type*}[DecidableEq α][DecidableEq β]
    {L:ℕ}{U:Finset α}{A:ℕ→Finset α}{r:ℕ→α→ℕ}(hU:∀j≤L,A j⊆U)
    (owner:α→Option β)(R:Finset β)(hR:16≤R.card)
    (hOwner:∀j≤L,∀a∈A j,∀v,owner a=some v→v∈R)(w:AdjacentSegment α→ℝ≥0∞):
    ((R.powersetCard (R.card/2)).card:ℝ≥0∞)*(∑c∈adjacentSegmentRoster L U A r,w c)≤
      256*∑H∈R.powersetCard (R.card/2),
        ∑c∈adjacentSegmentRoster L U (fun j=>retainedMarks owner H (A j)) r,
        if (∀v∈R\H,∀j∈Finset.Icc c.l c.u,∀a∈A j,owner a=some v→
            ¬(r j c.edge.1<r j a∧r j a<r j c.edge.2)) then w c else 0:=by
  classical
  let C:=adjacentSegmentRoster L U A r
  have hData:∀c∈C,∃W⊆R,W.card≤4∧∀H:Finset β,W⊆H→
      IsAdjacentSegment L (fun j=>retainedMarks owner H (A j)) r c:=
    fun c hc=>segment_four_object_witness ((adjacentSegmentRoster_mem hU c).mp hc) owner R hOwner
  let W:=fun c=>if hc:c∈C then Classical.choose (hData c hc) else ∅
  have hW:∀c∈C,W c⊆R∧(W c).card≤4:=by
    intro c hc
    unfold W
    rw [dif_pos hc]
    exact ⟨(Classical.choose_spec (hData c hc)).1,(Classical.choose_spec (hData c hc)).2.1⟩
  let good:=fun (H:Finset β) (c:AdjacentSegment α)=>∀v∈R\H,∀j∈Finset.Icc c.l c.u,∀a∈A j,owner a=some v→
            ¬(r j c.edge.1<r j a∧r j a<r j c.edge.2)
  refine (conflict_half_average R hR C (fun H=>adjacentSegmentRoster L U (fun j=>retainedMarks owner H (A j)) r) w W hW good ?_).trans_eq ?_
  · intro c hc H hH hSub
    have hRet:(IsAdjacentSegment L (fun j=>retainedMarks owner H (A j)) r c):=by
      have h:= (Classical.choose_spec (hData c hc)).2.2
      apply h
      simpa [W,hc] using hSub
    have hU':∀j≤L,retainedMarks owner H (A j)⊆U:=by
      intro j hj
      unfold retainedMarks
      exact (Finset.filter_subset _ _).trans (hU j hj)
    refine ⟨(adjacentSegmentRoster_mem hU' c).mpr hRet,?_⟩
    intro v hv j hj a ha hva
    have hOld:=(adjacentSegmentRoster_mem hU c).mp hc
    have hAdj:=hOld.2.2.1 j hj
    rcases he:c.edge with ⟨x,y⟩
    rw [he] at hAdj
    exact (adjacentPairs_mem.mp hAdj).2.2.2 a ha
  · congr 1
    apply Finset.sum_congr rfl
    intro H hH
    apply Finset.sum_congr rfl
    intro c hc
    by_cases hh:good H c <;> simp [hh,good] at *

end
end R604
