module
public import R604.ActualPlanarCoordinateQE

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section
universe u

theorem actual_components_card_le_points {X:Type u}[TopologicalSpace X]
    (S:Set X)[Finite S]:
    Finite (actualTopologicalComponents S)∧Nat.card (actualTopologicalComponents S)≤Nat.card S:=by
  classical
  let C:=actualTopologicalComponents S
  have H:∀K:C,∃x:S,K.val=connectedComponentIn S x.val:=by
    intro K
    obtain ⟨x,hx,hEq⟩:=K.property
    exact ⟨⟨x,hx⟩,hEq⟩
  choose r hr using H
  have hi:Function.Injective r:=by
    intro K K' h
    apply Subtype.ext
    rw [hr K,hr K',h]
  haveI:Finite C:=Finite.of_injective r hi
  exact ⟨inferInstance,Nat.card_le_card_of_injective r hi⟩

theorem actual_dimZero_coordinate_roster {Y:Set (Ambient 2)}{D:ℕ}
    (hY:SemialgebraicComplexity D Y)(hDim:realDimensionLE Y 0)(i:Fin 2):
    ∃T:Finset ℝ,T.card≤bivariateQEBudget D∧∀z∈Y,z i∈T:=by
  classical
  obtain ⟨a,ha,hDa,hYeq⟩:=hY
  obtain ⟨b,hb,hbd,hProj⟩:=actual_planar_coordinate_quantitative_qe a D ha hDa i
  rw [hYeq] at hProj
  have hEmpty:interior b.denotation=∅:=by
    by_contra h
    apply hDim 1 (by norm_num)
    exact ⟨scalarCoordinate i, Set.nonempty_iff_ne_empty.mpr (by rwa [←hProj])⟩
  refine ⟨b.realCut,b.realCut_card.trans ?_,?_⟩
  · exact (Nat.mul_le_mul hb hbd).trans_eq (by simp)
  · intro z hz
    have hS:scalarPoint (z i)∈b.denotation:=by
      rw [hProj]
      exact ⟨z,hz,scalarCoordinate_eval i z⟩
    have hZero:=b.cutPolynomial_boundary _ hS (by simp [hEmpty])
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (mvToUnivariate_ne_zero b.cutPolynomial_ne_zero)).mpr
    rw [Polynomial.IsRoot,mvToUnivariate_eval]
    exact hZero

/-- Exact ambient-two, intrinsic-zero branch bound independent of
wall degree, even when the wall polynomial itself is arbitrary. -/
theorem actual_planar_dimensionZero_branch_count {Y:Set (Ambient 2)}{D:ℕ}
    (hY:SemialgebraicComplexity D Y)(hDim:realDimensionLE Y 0)
    (Q:MvPolynomial (Fin 2) ℝ):
    let Z:={z∈Y|saEval Q z≠0}
    Finite (actualTopologicalComponents Z)∧
      Nat.card (actualTopologicalComponents Z)≤(bivariateQEBudget D)^2:=by
  classical
  obtain ⟨T₀,hT₀,h0⟩:=actual_dimZero_coordinate_roster hY hDim 0
  obtain ⟨T₁,hT₁,h1⟩:=actual_dimZero_coordinate_roster hY hDim 1
  let Z:={z∈Y|saEval Q z≠0}
  let f:Z→T₀×T₁:=fun z=>⟨⟨z.val 0,h0 z.val z.property.1⟩,⟨z.val 1,h1 z.val z.property.1⟩⟩
  have hf:Function.Injective f:=by
    intro z z' h
    apply Subtype.ext
    ext i
    fin_cases i
    · exact congrArg (fun w:T₀×T₁=>w.1.val) h
    · exact congrArg (fun w:T₀×T₁=>w.2.val) h
  haveI:Finite Z:=Finite.of_injective f hf
  have H:=actual_components_card_le_points Z
  refine ⟨H.1,H.2.trans ?_⟩
  have H2:=Nat.card_le_card_of_injective f hf
  apply H2.trans
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,pow_two]
  exact Nat.mul_le_mul hT₀ hT₁

end
end R604
