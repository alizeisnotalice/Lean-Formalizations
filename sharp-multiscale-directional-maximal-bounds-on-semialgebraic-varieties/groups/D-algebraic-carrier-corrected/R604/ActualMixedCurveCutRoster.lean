module
public import R604.ActualPreparedCurveBranchCount

@[expose] public section
namespace R604
open Set Filter Polynomial UniqueFactorizationMonoid
open scoped Topology
noncomputable section

theorem actual_mixed_curve_cut_roster {P Q:RealBivariate}{M L:ℕ}
    (hP:P≠0)(hDP:bivariateDegreeLE P M)(hDQ:bivariateDegreeLE Q L):
    ∃T:Finset ℝ,T.card≤(2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(2*M*L)∧
      ∀x y:ℝ,x<y→(∀t∈Icc x y,t∉T)→
        ∀g:ℝ→ℝ,ContinuousOn g (Icc x y)→
        (∀t∈Icc x y,bivariateEval P t (g t)=0)→
        bivariateEval Q x (g x)≠0→∀z∈Icc x y,bivariateEval Q z (g z)≠0:=by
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
  refine ⟨T,hT,?_⟩
  intro x y hlt hNo g hG hRoot hx z hz
  obtain ⟨p,hp,hdeg,hPRoot⟩:=hFixed (Icc x y) isPreconnected_Icc
    ⟨x,le_rfl,hlt.le⟩ (fun t ht h=>hNo t ht (Finset.mem_union_left _ h))
    g hG hRoot
  rcases HE p hp hdeg with hAll|hCut
  · exact False.elim (hx (hAll x (g x) (hPRoot x ⟨le_rfl,hlt.le⟩)))
  · intro hq
    exact hNo z hz (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,
          hCut z (g z) (hPRoot z hz) hq⟩))

end
end R604
