module
public import R604.PublicPaperVocabulary
public import R604.ActualMixedResultantCut

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section
universe u

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualTopologicalComponents

/-- A continuous graph image of a set with a finite interval-cut
classification inherits the genuine topological component bound. -/
theorem actual_component_bound_continuous_cutImage {X:Type u}[TopologicalSpace X]
    (T:Finset ℝ)(S:Set ℝ)(F:ℝ→X)(hF:ContinuousOn F S)
    (hSame:∀x∈S,∀y∈S,x≤y→cutLabel T x=cutLabel T y→Icc x y⊆S):
    Finite (actualTopologicalComponents (F '' S))∧
      Nat.card (actualTopologicalComponents (F '' S))≤2*(T.card+1):=by
  classical
  let C:=actualTopologicalComponents (F '' S)
  have hRep:∀K:C,∃x∈S,K.val=connectedComponentIn (F '' S) (F x):=by
    intro K
    obtain ⟨z,hz,hEq⟩:=K.property
    obtain ⟨x,hx,rfl⟩:=hz
    exact ⟨x,hx,hEq⟩
  choose rep hr heq using hRep
  let f:C→Fin (T.card+1)×Bool:=fun K=>cutLabel T (rep K)
  have hComp:∀x∈S,∀y∈S,x≤y→cutLabel T x=cutLabel T y→
      connectedComponentIn (F '' S) (F x)=connectedComponentIn (F '' S) (F y):=by
    intro x hx y hy hxy hL
    have hSub:=hSame x hx y hy hxy hL
    have hConn:IsPreconnected (F '' Icc x y):=
      isPreconnected_Icc.image F (hF.mono hSub)
    have hIm:F '' Icc x y⊆F '' S:=image_mono hSub
    have hC:=hConn.subset_connectedComponentIn
      (show F x∈F '' Icc x y from ⟨x,⟨le_rfl,hxy⟩,rfl⟩) hIm
    exact connectedComponentIn_eq (hC ⟨y,⟨hxy,le_rfl⟩,rfl⟩)
  have hf:Function.Injective f:=by
    intro K K' h
    apply Subtype.ext
    rw [heq K,heq K']
    rcases le_total (rep K) (rep K') with hxy|hyx
    · exact hComp _ (hr K) _ (hr K') hxy h
    · exact (hComp _ (hr K') _ (hr K) hyx h.symm).symm
  have :Finite C:=Finite.of_injective f hf
  refine ⟨inferInstance,?_⟩
  have H:=Nat.card_le_card_of_injective f hf
  simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at H
  simpa [Nat.mul_comm] using H

theorem actual_irreducible_curve_branch_count {p q:RealBivariate}{M L:ℕ}
    (hp:Irreducible p)(hDeg:0<p.natDegree)(hP:bivariateDegreeLE p M)
    (hQ:bivariateDegreeLE q L)(g:ℝ→ℝ)(J:Set ℝ)(hJ:OrdConnected J)
    (hC:ContinuousOn g J)(hRoot:∀t∈J,bivariateEval p t (g t)=0):
    let Y:=(fun t:ℝ=>(t,g t)) '' {t∈J|bivariateEval q t (g t)≠0}
    Finite (actualTopologicalComponents Y)∧
      Nat.card (actualTopologicalComponents Y)≤2*(2*M*L+1):=by
  let S:={t∈J|bivariateEval q t (g t)≠0}
  let F:=fun t:ℝ=>(t,g t)
  have hF:ContinuousOn F S:=continuousOn_id.prodMk (hC.mono (fun _ h=>h.1))
  rcases actual_irreducible_branch_mixed_cut hp hDeg hP hQ with hAll|⟨T,hT,hCut⟩
  · have hS:S=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact ht.2 (hAll t (g t) (hRoot t ht.1))
    have H:=actual_component_bound_continuous_cutImage ∅ S F hF
      (by rw [hS];simp)
    exact ⟨H.1,H.2.trans (by simp)⟩
  · have H:=actual_component_bound_continuous_cutImage T S F hF (by
      intro x hx y hy hxy hLabel
      intro z hz
      have hj:z∈J:=hJ.out hx.1 hy.1 hz
      refine ⟨hj,?_⟩
      rcases lt_or_eq_of_le hxy with hlt|rfl
      · intro hq
        exact cutLabel_equal_no_root hlt hLabel z hz (hCut z (g z) (hRoot z hj) hq)
      · have he:z=x:=le_antisymm hz.2 hz.1
        exact he.symm ▸ hx.2)
    exact ⟨H.1,H.2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hT _))⟩

end
end R604
