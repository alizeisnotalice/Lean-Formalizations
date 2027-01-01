module
public import R604.ActualMixedCurveBranchCount

@[expose] public section
namespace R604
open Set Polynomial UniqueFactorizationMonoid
noncomputable section

/-- A genuine continuous graph satisfying a nonzero bivariate
polynomial admits the mixed linear wall degree component count,
without needing the graph to stay on one irreducible factor. -/
theorem actual_prepared_curve_branch_count {P Q:RealBivariate}{M L:ℕ}
    (hP:P≠0)(hDP:bivariateDegreeLE P M)(hDQ:bivariateDegreeLE Q L)
    (g:ℝ→ℝ)(J:Set ℝ)(hJ:OrdConnected J)
    (hG:ContinuousOn g J)(hRoot:∀t∈J,bivariateEval P t (g t)=0):
    let Y:=(fun t:ℝ=>(t,g t)) '' {t∈J|bivariateEval Q t (g t)≠0}
    Finite (actualTopologicalComponents Y)∧
      Nat.card (actualTopologicalComponents Y)≤2*((2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(2*M*L)+1):=by
  classical
  obtain ⟨V,hV,hFixed⟩:=actual_bivariate_branch_fixed hP hDP
  let F:=bivariateFactors P
  have hCuts:∀p:RealBivariate,∃T:Finset ℝ,T.card≤2*M*L∧
      (p∈F→0<p.natDegree→
        ((∀t y:ℝ,bivariateEval p t y=0→bivariateEval Q t y=0)∨
          ∀t y:ℝ,bivariateEval p t y=0→bivariateEval Q t y=0→t∈T)):=by
    intro p
    by_cases h:p∈F∧0<p.natDegree
    · obtain ⟨hIrred,hD⟩:=bivariateFactors_properties hP hDP h.1
      rcases actual_irreducible_branch_mixed_cut hIrred h.2 hD hDQ with hAll|⟨T,hT,hCut⟩
      · exact ⟨∅,by simp,fun _ _=>Or.inl hAll⟩
      · exact ⟨T,hT,fun _ _=>Or.inr hCut⟩
    · exact ⟨∅,by simp,fun hp hdeg=>False.elim (h ⟨hp,hdeg⟩)⟩
  choose E hE HE using hCuts
  let T:=V∪F.biUnion E
  have hT:T.card≤(2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(2*M*L):=by
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add hV
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (fun p _=>hE p)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (bivariateFactors_card hP hDP)
  let S:={t∈J|bivariateEval Q t (g t)≠0}
  let G:=fun t:ℝ=>(t,g t)
  have hC:ContinuousOn G S:=continuousOn_id.prodMk (hG.mono (fun _ h=>h.1))
  have H:=actual_component_bound_continuous_cutImage T S G hC (by
    intro x hx y hy hxy hLabel z hz
    have hI:Icc x y⊆J:=hJ.out hx.1 hy.1
    refine ⟨hI hz,?_⟩
    rcases lt_or_eq_of_le hxy with hlt|rfl
    · have hNo:=cutLabel_equal_no_root hlt hLabel
      obtain ⟨p,hp,hdeg,hPRoot⟩:=hFixed (Icc x y) isPreconnected_Icc
        ⟨x,le_rfl,hxy⟩ (fun t ht h=>hNo t ht (Finset.mem_union_left _ h))
        g (hG.mono hI) (fun t ht=>hRoot t (hI ht))
      rcases HE p hp hdeg with hAll|hCut
      · exact False.elim (hx.2 (hAll x (g x) (hPRoot x ⟨le_rfl,hxy⟩)))
      · intro hq
        exact hNo z hz (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,
          hCut z (g z) (hPRoot z hz) hq⟩))
    · have he:z=x:=le_antisymm hz.2 hz.1
      exact he.symm ▸ hx.2)
  exact ⟨H.1,H.2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hT _))⟩

end
end R604
