module
public import R604.ActualBivariateCoefficientCuts

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

/-- The finite cut is produced from the literal algebraic root
polynomial, whether reducible, repeated, or with vertical factors.
Each surviving connected differentiable branch is zero or obeys
the original relative logarithmic derivative inequality, with
explicit polynomial complexity and no monotonicity premise. -/
theorem actual_algebraic_logder {p:RealBivariate}{M:ℕ}
    (hp:p≠0)(hP:bivariateDegreeLE p M):
    ∃T:Finset ℝ,T.card≤(2*M)*M+(2*M)^2*(2*M^2)+
        (2*M)*(8*(3*M+1)^2+(M+1)*M+2*(M+1)^2)∧
      ∀a c:ℝ,a<c→(∀u∈Ioo a c,u∉T)→∀g g':ℝ→ℝ,
      (∀u∈Ioo a c,HasDerivAt g (g' u) u)→
      (∀u∈Ioo a c,bivariateEval p u (g u)=0)→
      (∀u∈Ioo a c,g u=0)∨
      ((∀u∈Ioo a c,g u≠0)∧∀t∈Ioo a c,|g' t/g t|≤20*((M:ℝ)+1)^4/markerDistance a c t):=by
  classical
  obtain ⟨T₀,hT₀,H₀⟩:=actual_bivariate_branch_fixed hp hP
  let F:=(bivariateFactors p).filter (fun q=>0<q.natDegree)
  let B:=8*(3*M+1)^2+(M+1)*M+2*(M+1)^2
  have H:∀q∈F,∃U:Finset ℝ,U.card≤B∧∀a c:ℝ,a<c→(∀u∈Ioo a c,u∉U)→∀g g':ℝ→ℝ,
      (∀u∈Ioo a c,HasDerivAt g (g' u) u)→
      (∀u∈Ioo a c,bivariateEval q u (g u)=0)→
      (∀u∈Ioo a c,g u=0)∨
      ((∀u∈Ioo a c,g u≠0)∧∀t∈Ioo a c,|g' t/g t|≤20*((M:ℝ)+1)^4/markerDistance a c t):=by
    intro q hq
    have hq':=Finset.mem_filter.mp hq
    have hQ:=bivariateFactors_properties hp hP hq'.1
    obtain ⟨U,hU,HU⟩:=actual_irreducible_bivariate_logder hQ.1 hq'.2 hQ.2
    have hX:bivariateDegreeLE (Polynomial.X:RealBivariate) (M+1):=by
      constructor
      · simp
      · intro i;rw [Polynomial.coeff_X];split_ifs <;> simp
    rcases actual_irreducible_branch_cut (q:=Polynomial.X) hQ.1 hq'.2 (bivariateDegreeLE_mono hQ.2 (by omega)) hX with hz|⟨V,hV,HV⟩
    · refine ⟨U,hU.trans (by dsimp [B];omega),?_⟩
      intro a c hac hNo g g' hg hRoot
      exact Or.inl fun u hu=>by simpa [bivariateEval_X] using hz _ _ (hRoot u hu)
    · refine ⟨U∪V,(Finset.card_union_le _ _).trans (by dsimp [B];omega),?_⟩
      intro a c hac hNo g g' hg hRoot
      have hG:∀t∈Ioo a c,g t≠0:=by
        intro t ht h
        exact hNo t ht (Finset.mem_union_right _ (HV t (g t) (hRoot t ht) (by simpa only [bivariateEval_X] using h)))
      exact Or.inr ⟨hG,HU a c hac (fun t ht h=>hNo t ht (Finset.mem_union_left _ h)) g g' hg hG hRoot⟩
  choose U hU HU using H
  let T₁:=F.biUnion (fun q=>if h:q∈F then U q h else ∅)
  have hT₁:T₁.card≤(2*M)*B:=by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (fun q hq=>by rw [dif_pos hq];exact hU q hq)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (bivariateFactors_card hp hP))
  refine ⟨T₀∪T₁,(Finset.card_union_le _ _).trans (Nat.add_le_add hT₀ hT₁),?_⟩
  intro a c hac hNo g g' hg hRoot
  obtain ⟨q,hq,hDeg,hRootQ⟩:=H₀ (Ioo a c) isPreconnected_Ioo (nonempty_Ioo.mpr hac)
      (fun t ht h=>hNo t ht (Finset.mem_union_left _ h)) g
      (fun t ht=>(hg t ht).continuousAt.continuousWithinAt) hRoot
  have hqF:q∈F:=Finset.mem_filter.mpr ⟨hq,hDeg⟩
  have hNoU:∀t∈Ioo a c,t∉U q hqF:=by
    intro t ht h
    apply hNo t ht
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨q,hqF,by rw [dif_pos hqF];exact h⟩
  exact HU q hqF a c hac hNoU g g' hg hRootQ

end
end R604
