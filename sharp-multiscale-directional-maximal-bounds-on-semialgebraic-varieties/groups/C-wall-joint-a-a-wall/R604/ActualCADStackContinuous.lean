module
public import R604.ActualCADStackSamples

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section

def cadStackSample {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(k:ℕ)(b:Bool)(x:Ambient n):ℝ:=
  cadFiberStackSample (cadRealRootUnion (D:=D) F x) k b

theorem cadStackSample_continuous {n s D N:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:C,(cadRealRootUnion (D:=D) F x.val).card=N)(k:ℕ)(b:Bool):
    Continuous fun x:C=>cadStackSample (D:=D) F k b x.val:=by
  change Continuous fun x:C=>cadFiberStackSample (cadRealRootUnion (D:=D) F x.val) k b
  simp only [cadFiberStackSample,hN]
  split_ifs
  · exact cadRankedSection_continuous F hF C hC k
  · exact continuous_const
  · exact (cadRankedSection_continuous F hF C hC 0).sub continuous_const
  · exact (cadRankedSection_continuous F hF C hC (k-1)).add continuous_const
  · exact ((cadRankedSection_continuous F hF C hC (k-1)).add
      (cadRankedSection_continuous F hF C hC k)).div_const _

theorem cadStackSample_exact_label {n s D N:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(C:Set (Ambient n))
    (hN:∀x:C,(cadRealRootUnion (D:=D) F x.val).card=N)
    (k:ℕ)(b:Bool)(hk:CADValidStackLabel N k b)(x:C):
    realRootRank (cadRealRootUnion (D:=D) F x.val)
      (cadStackSample (D:=D) F k b x.val)=k∧
      (cadStackSample (D:=D) F k b x.val∈cadRealRootUnion (D:=D) F x.val↔ b=true):=by
  exact cadFiberStackSample_spec _ _ _ (by rw [hN x];exact hk)

theorem cadRealPolynomial_eval_continuous_of_sample {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(i:CADDerivativeIndex s D)
    (t:C→ℝ)(ht:Continuous t):
    Continuous fun x:C=>(cadSpecializedRealPolynomial F i x.val).eval (t x):=by
  have H:∀x:C,(cadSpecializedRealPolynomial F i x.val).eval (t x)=
      ∑j∈Finset.range (D+1),
        saEval ((cadProjectedDerivative F i).coeff j) x.val*(t x)^j :=by
    intro x
    unfold cadSpecializedRealPolynomial
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt
      (cadProjectedDerivative_specialized_natDegree F hF i x.val) (Nat.lt_succ_self D))]
    apply Finset.sum_congr rfl
    intro j _
    rw [parameterPolynomialSpecialize,Polynomial.coeff_map]
    rfl
  simp_rw [H]
  apply continuous_finsetSum
  intro j _
  exact ((saEval_continuous _).comp continuous_subtype_val).mul (ht.pow j)

theorem cadStackSample_zero_locallyConstant {n s D N:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:C,(cadRealRootUnion (D:=D) F x.val).card=N)
    (k:ℕ)(b:Bool)(hk:CADValidStackLabel N k b)(i:CADDerivativeIndex s D):
    IsLocallyConstant fun x:C=>
      (cadSpecializedRealPolynomial F i x.val).eval (cadStackSample (D:=D) F k b x.val)=0:=by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  by_cases hx:cadSpecializedRealPolynomial F i x.val=0
  · have hy:∀y:C,cadSpecializedRealPolynomial F i y.val=0:=fun y=>
      (cadProjectedDerivative_degree_constancy F hF (hC x.val x.property y.val y.property) i).1.mp hx
    filter_upwards with y
    simp [hx,hy]
  have hy:∀y:C,cadSpecializedRealPolynomial F i y.val≠0:=fun y H=>
    hx ((cadProjectedDerivative_degree_constancy F hF (hC x.val x.property y.val y.property) i).1.mpr H)
  cases b with
  | false=>
    have H:∀y:C,(cadSpecializedRealPolynomial F i y.val).eval
        (cadStackSample (D:=D) F k false y.val)≠0:=by
      intro y h
      have H1:cadStackSample (D:=D) F k false y.val∈
          (cadSpecializedRealPolynomial F i y.val).roots.toFinset:=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hy y)).mpr h)
      have H2:cadStackSample (D:=D) F k false y.val∈cadRealRootUnion (D:=D) F y.val:=
        Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,H1⟩
      exact Bool.false_ne_true ((cadStackSample_exact_label F C hN k false hk y).2.mp H2)
    filter_upwards with y
    simp [H x,H y]
  | true=>
    have hK:∀z:C,k<(cadRealRootUnion (D:=D) F z.val).card:=by
      intro z;rw [hN z];exact hk.2 rfl
    have H:=((cadRankedSection_membership_locallyConstant F hF C hC k i hK).eventually_eq x)
    filter_upwards [H] with y hyEq
    have Hx:cadStackSample (D:=D) F k true x.val∈
        (cadSpecializedRealPolynomial F i x.val).roots.toFinset↔
        (cadSpecializedRealPolynomial F i x.val).eval (cadStackSample (D:=D) F k true x.val)=0:=
      Multiset.mem_toFinset.trans (Polynomial.mem_roots hx)
    have Hy:cadStackSample (D:=D) F k true y.val∈
        (cadSpecializedRealPolynomial F i y.val).roots.toFinset↔
        (cadSpecializedRealPolynomial F i y.val).eval (cadStackSample (D:=D) F k true y.val)=0:=
      Multiset.mem_toFinset.trans (Polynomial.mem_roots (hy y))
    exact propext (Hy.symm.trans ((Iff.of_eq hyEq).trans Hx))

end
end R604
