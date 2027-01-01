module
public import R604.ActualCADGeneralAnalyticRoot

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section

theorem polynomial_simpleIteratedRoot (p:ℝ[X])(hp:p≠0)(r:ℝ)(hr:p.eval r=0):
    ∃j:ℕ,j<p.natDegree∧((Polynomial.derivative^[j]) p).eval r=0∧
      (Polynomial.derivative ((Polynomial.derivative^[j]) p)).eval r≠0:=by
  induction hN:p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih=>
    have hPos:0<p.natDegree:=by
      by_contra h
      have he:p.natDegree=0:=by omega
      have HC:=Polynomial.eq_C_of_natDegree_eq_zero he
      rw [HC,Polynomial.eval_C] at hr
      rw [HC,hr,map_zero] at hp
      contradiction
    by_cases hD:p.derivative.eval r=0
    · have hpD:p.derivative≠0:=Polynomial.derivative_ne_zero.mpr (ne_of_gt hPos)
      have H:=Polynomial.natDegree_derivative_lt (ne_of_gt hPos)
      obtain ⟨j,hj,hR,hS⟩:=ih p.derivative.natDegree (by omega) p.derivative hpD hD rfl
      refine ⟨j+1,by rw [Polynomial.natDegree_derivative] at hj;omega,?_,?_⟩
      · simpa [Function.iterate_succ_apply] using hR
      · simpa [Function.iterate_succ_apply] using hS
    · exact ⟨0,by omega,hr,hD⟩

theorem cadSpecializedRealPolynomial_succ {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(x:Ambient n)
    (i:Fin s)(j:ℕ)(hj:j<D):
    (cadSpecializedRealPolynomial (D:=D) F (i,⟨j,Nat.lt_succ_of_lt hj⟩) x).derivative=
      cadSpecializedRealPolynomial (D:=D) F (i,⟨j+1,by omega⟩) x:=by
  simp only [cadSpecializedRealPolynomial_iterated_derivative]
  rw [Function.iterate_succ_apply']

/-- One simple derivative-index equation is valid on each nonempty
preconnected projection cell: every ordinate of the selected root section
satisfies the equation and its last-coordinate derivative is nonzero.
Nullified original fibers are handled by genuine nonzero root membership. -/
theorem actual_cad_simple_root_equation {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hConn:IsPreconnected C)(hNon:C.Nonempty)(k:ℕ)
    (hk:∀x:C,k<(cadRealRootUnion (D:=D) F x.val).card):
    ∃i:CADDerivativeIndex s D,i.2.val<D∧
      ∀x:C,(cadSpecializedRealPolynomial F i x.val).eval
        (cadRankedSection (D:=D) F k x.val)=0∧
      (cadSpecializedRealPolynomial F i x.val).derivative.eval
        (cadRankedSection (D:=D) F k x.val)≠0:=by
  obtain ⟨x,hx⟩:=hNon
  let a:C:=⟨x,hx⟩
  let R:=cadRankedSection (D:=D) F k x
  obtain ⟨r,hr,hRank⟩:=realRootRank_exists _ k (hk a)
  have hrR:r=R:=(rankedRootValue_eq hr hRank).symm
  rw [hrR] at hr
  obtain ⟨j,_,hR⟩:=Finset.mem_biUnion.mp hr
  change R∈(cadSpecializedRealPolynomial F j x).roots.toFinset at hR
  have hp:cadSpecializedRealPolynomial F j x≠0:=fun H=>by simp [H] at hR
  have hPr:=(Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hR)
  obtain ⟨l,hl,h0,h1⟩:=polynomial_simpleIteratedRoot _ hp R hPr
  let p:=parameterPolynomialSpecialize (splitLastPolynomial (F j.1)) x
  have hpDegree:p.natDegree≤D:=by
    unfold p parameterPolynomialSpecialize
    exact Polynomial.natDegree_map_le.trans ((splitLastPolynomial_natDegree _).trans (hF j.1))
  have Hdeg:(cadSpecializedRealPolynomial F j x).natDegree≤D-j.2.val:=by
    rw [cadSpecializedRealPolynomial_iterated_derivative]
    exact (Polynomial.natDegree_iterate_derivative _ _).trans (Nat.sub_le_sub_right hpDegree _)
  have hJ:l+j.2.val<D:=by omega
  let i:CADDerivativeIndex s D:=(j.1,⟨l+j.2.val,by omega⟩)
  let i':CADDerivativeIndex s D:=(j.1,⟨l+j.2.val+1,by omega⟩)
  have hEq:cadSpecializedRealPolynomial F i x=
      (Polynomial.derivative^[l]) (cadSpecializedRealPolynomial F j x):=by
    rw [cadSpecializedRealPolynomial_iterated_derivative,cadSpecializedRealPolynomial_iterated_derivative]
    exact Function.iterate_add_apply _ _ _ _
  have hi0:(cadSpecializedRealPolynomial F i x).eval R=0:=hEq.symm ▸ h0
  have hi1:(cadSpecializedRealPolynomial F i x).derivative.eval R≠0:=hEq.symm ▸ h1
  have hSuc:∀y:Ambient n,(cadSpecializedRealPolynomial F i y).derivative=
      cadSpecializedRealPolynomial F i' y:=fun y=>cadSpecializedRealPolynomial_succ F y j.1 _ hJ
  have hi:cadSpecializedRealPolynomial F i x≠0:=fun H=>by simp [H] at hi1
  have hi':cadSpecializedRealPolynomial F i' x≠0:=fun H=>by rw [hSuc x,H,Polynomial.eval_zero] at hi1;exact hi1 rfl
  have hMem:R∈(cadSpecializedRealPolynomial F i x).roots.toFinset:=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hi).mpr hi0)
  have hNot:R∉(cadSpecializedRealPolynomial F i' x).roots.toFinset:=by
    intro H
    exact hi1 (by rw [hSuc x];exact (Polynomial.mem_roots hi').mp (Multiset.mem_toFinset.mp H))
  letI:PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp hConn
  have hAll:∀y:C,cadRankedSection (D:=D) F k y.val∈(cadSpecializedRealPolynomial F i y.val).roots.toFinset:=by
    intro y
    rw [←(cadRankedSection_membership_locallyConstant F hF C hC k i hk).apply_eq_of_isPreconnected
      isPreconnected_univ (Set.mem_univ a) (Set.mem_univ y)]
    exact hMem
  have hAllNot:∀y:C,cadRankedSection (D:=D) F k y.val∉(cadSpecializedRealPolynomial F i' y.val).roots.toFinset:=by
    intro y
    rw [←(cadRankedSection_membership_locallyConstant F hF C hC k i' hk).apply_eq_of_isPreconnected
      isPreconnected_univ (Set.mem_univ a) (Set.mem_univ y)]
    exact hNot
  refine ⟨i,hJ,?_⟩
  intro y
  have hy:cadSpecializedRealPolynomial F i y.val≠0:=fun H=>hi
    ((cadProjectedDerivative_degree_constancy F hF (hC x hx y.val y.property) i).1.mpr H)
  have hy':cadSpecializedRealPolynomial F i' y.val≠0:=fun H=>hi'
    ((cadProjectedDerivative_degree_constancy F hF (hC x hx y.val y.property) i').1.mpr H)
  refine ⟨(Polynomial.mem_roots hy).mp (Multiset.mem_toFinset.mp (hAll y)),?_⟩
  rw [hSuc y.val]
  intro H
  exact hAllNot y (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hy').mpr H))

end
end R604
