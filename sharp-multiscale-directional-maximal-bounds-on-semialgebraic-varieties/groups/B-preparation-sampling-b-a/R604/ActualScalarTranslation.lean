module
public import R604.ActualInverseMonotoneTranslation

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def algebraicMonotoneCutBudget (M:ℕ):ℕ:=
  (2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(4*M^2)

def algebraicTranslationBudget (M:ℕ):ℕ:=
  algebraicMonotoneCutBudget M +
    (algebraicMonotoneCutBudget M+2)^2*(2*algebraicLogCutBudget M+3)

/-- Quantitative translation on an arbitrary differentiable branch of
an actual nonzero bivariate polynomial. The finite candidate set
includes the exact cut values, the constants from constant pieces,
and the finite inverse cuts from all adjacent cut intervals. The
distance always retains the original l,r even for a strict subinterval. -/
theorem actual_algebraic_translation {p:MvPolynomial (Fin 2) ℝ}{M:ℕ}
    (hp:p≠0)(hD:p.totalDegree≤M){g dg:ℝ→ℝ}{l r a c:ℝ}
    (hac:a<c)(hSub:Ioo a c⊆Ioo l r)
    (hg:∀t∈Ioo a c,HasDerivAt g (dg t) t)
    (hRoot:∀t∈Ioo a c,saEval p (scalarGraphPoint t (g t))=0):
    ∃Q:Finset ℝ,Q.card≤algebraicTranslationBudget M∧∀t∈Ioo a c,∃q∈Q,
      |g t-q|≤20*((M:ℝ)+1)^4*markerDistance l r t*|dg t|:=by
  classical
  let b:=mvToBivariate p
  have hb:b≠0:=by intro h;exact hp (mvToBivariate_injective (h.trans (map_zero _).symm))
  have hB:bivariateDegreeLE b M:=bivariateDegreeLE_mono (mvToBivariate_degree p) hD
  obtain ⟨T,hT,HT⟩:=actual_algebraic_monotone hb hB
  have hT':T.card≤algebraicMonotoneCutBudget M:=hT
  let E:=insert a (insert c T)
  let Good:=fun z:ℝ×ℝ=>z.1<z.2 ∧ Ioo z.1 z.2⊆Ioo a c ∧ ∀t∈Ioo z.1 z.2,t∉T
  have hU:∀z:ℝ×ℝ,∃U:Finset ℝ,U.card≤2*algebraicLogCutBudget M+3 ∧
      (Good z→∀t∈Ioo z.1 z.2,∃q∈U,
        |g t-q|≤20*((M:ℝ)+1)^4*markerDistance l r t*|dg t|):=by
    intro z
    by_cases h:Good z
    · have hRoot' : ∀t∈Ioo z.1 z.2,bivariateEval b t (g t)=0:=by
        intro t ht
        rw [show b=mvToBivariate p from rfl,mvToBivariate_eval]
        exact hRoot t (h.2.1 ht)
      rcases HT z.1 z.2 h.1 h.2.2 g dg (fun t ht=>hg t (h.2.1 ht)) hRoot' with hConst|⟨hNonzero,hMono⟩
      · refine ⟨{g ((z.1+z.2)/2)},by simp,?_⟩
        intro _ t ht
        refine ⟨g ((z.1+z.2)/2),Finset.mem_singleton_self _,?_⟩
        rw [hConst t ht,sub_self,abs_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (markerDistance_pos (hSub (h.2.1 ht))).le) (abs_nonneg _)
      · obtain ⟨Q,hQ,HQ⟩:=actual_inverse_monotone_translation hp hD h.1
          (h.2.1.trans hSub) (fun t ht=>hg t (h.2.1 ht)) hNonzero
          (fun t ht=>hRoot t (h.2.1 ht)) hMono
        exact ⟨Q,hQ,fun _=>HQ⟩
    · exact ⟨∅,by simp,fun hh=>(h hh).elim⟩
  choose U hUcard HU using hU
  let Q:=T.image g ∪ (E.product E).biUnion U
  have hE:E.card≤T.card+2:=by
    unfold E
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _)
  have hQ:Q.card≤algebraicTranslationBudget M:=by
    unfold Q algebraicTranslationBudget
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add ((Finset.card_image_le).trans hT')
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (fun z _=>hUcard z)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    change (E ×ˢ E).card * (2*algebraicLogCutBudget M+3) ≤ _
    rw [Finset.card_product,pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hE.trans (Nat.add_le_add_right hT' _))
      (hE.trans (Nat.add_le_add_right hT' _)))
  refine ⟨Q,hQ,?_⟩
  intro t ht
  by_cases h:t∈T
  · refine ⟨g t,Finset.mem_union_left _ (Finset.mem_image_of_mem _ h),?_⟩
    rw [sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (markerDistance_pos (hSub ht)).le) (abs_nonneg _)
  · obtain ⟨a',ha',c',hc',ht',hSub',hNo'⟩:=actual_cut_interval T ht h
    have hh:Good (a',c'):=⟨ht'.1.trans ht'.2,hSub',hNo'⟩
    obtain ⟨q,hq,hq'⟩:=HU (a',c') hh t ht'
    exact ⟨q,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(a',c'),Finset.mem_product.mpr ⟨ha',hc'⟩,hq⟩),hq'⟩

/-- Scalar numerical content of paper Lemma 5.2, for an actual
Boolean semialgebraic graph on a bounded subinterval. The selected
constants are real numbers independent of t and have a polynomial
cardinality budget. No input root relation or partition is assumed.
Uniform semialgebraic selection in additional parameters is separate. -/
theorem actual_semialgebraic_scalar_translation {g dg:ℝ→ℝ}{D:ℕ}{l r a c:ℝ}
    (hac:a<c)(hSub:Ioo a c⊆Ioo l r)
    (hS:SemialgebraicComplexity D (scalarGraphOn g (Ioo a c)))
    (hg:∀t∈Ioo a c,HasDerivAt g (dg t) t):
    let M:=D^2
    ∃Q:Finset ℝ,Q.card≤algebraicTranslationBudget M∧∀t∈Ioo a c,∃q∈Q,
      |g t-q|≤20*((M:ℝ)+1)^4*markerDistance l r t*|dg t|:=by
  obtain ⟨p,hp,hD,hEq⟩:=actual_semialgebraic_graph_polynomial hS (scalarGraph_lastCoordinate g (Ioo a c))
  exact actual_algebraic_translation hp hD hac hSub hg (fun t ht=>hEq _ ⟨t,ht,rfl⟩)

end
end R604
