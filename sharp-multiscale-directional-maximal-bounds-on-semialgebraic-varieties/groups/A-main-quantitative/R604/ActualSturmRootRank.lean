module
public import R604.ActualSturmBooleanExistence

@[expose] public section
namespace R604
open Set Polynomial SignType
noncomputable section

def rootRankQueries (t:ℝ):ScalarSignQueries:=[(1,C t-X),(1,(C t-X)*(C t-X))]

theorem rootRankQueries_eval (t x:ℝ):
    ScalarSignQueries.eval (rootRankQueries t) x = if x<t then 2 else 0:=by
  simp only [rootRankQueries,ScalarSignQueries.eval,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,one_mul,add_zero,polynomialSignValue,Polynomial.eval_mul,
    Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,sign_mul,SignType.coe_mul]
  rcases lt_trichotomy x t with h|h|h
  · have H:0<t-x:=sub_pos.mpr h
    simp [h,sign_pos H]
  · subst t
    simp
  · have H:t-x<0:=sub_neg.mpr h
    simp [h.not_gt,sign_neg H]

def lowerRootRank (p:Polynomial ℝ)(t:ℝ):ℕ:=
  (p.roots.toFinset.filter (·<t)).card

theorem sturmRootRank_exact (p:Polynomial ℝ)(t:ℝ):
    sturmBooleanCount p (rootRankQueries t)=2*(lowerRootRank p t:ℤ):=by
  rw [sturmBooleanCount_eq,queryRootCount_eq]
  simp_rw [rootRankQueries_eval]
  rw [←Finset.sum_filter]
  simp [lowerRootRank,mul_comm]

theorem lowerRootRank_le_degree (p:Polynomial ℝ)(t:ℝ):
    lowerRootRank p t≤p.natDegree:=
  (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans p.card_roots')

theorem lowerRootRank_strict {p:Polynomial ℝ}{s t:ℝ}
    (hs:s∈p.roots.toFinset)(h:s<t):lowerRootRank p s<lowerRootRank p t:=by
  unfold lowerRootRank
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      (Finset.mem_filter.mp hx).2.trans h⟩
  · intro he
    have hsT:s∈p.roots.toFinset.filter (·<t):=Finset.mem_filter.mpr ⟨hs,h⟩
    rw [←he] at hsT
    exact lt_irrefl _ (Finset.mem_filter.mp hsT).2

/-- Genuine ordered root selection, computed by two signed Sturm
queries, valid even at multiple roots and at the selected endpoint.
The explicit formula controls the number of queries, but has not yet
been compiled into a joint polynomial-size parameter formula. -/
theorem actual_sturm_root_rank_graph (p:Polynomial ℝ)(k:ℕ):
    ∀s t:ℝ, s∈p.roots.toFinset→t∈p.roots.toFinset→
      sturmBooleanCount p (rootRankQueries s)=2*(k:ℤ)→
      sturmBooleanCount p (rootRankQueries t)=2*(k:ℤ)→s=t:=by
  intro s t hs ht hS hT
  rw [sturmRootRank_exact] at hS hT
  have hE:lowerRootRank p s=lowerRootRank p t:=by omega
  rcases lt_trichotomy s t with h|h|h
  · exact ((lowerRootRank_strict hs h).ne hE).elim
  · exact h
  · exact ((lowerRootRank_strict ht h).ne hE.symm).elim

end
end R604
