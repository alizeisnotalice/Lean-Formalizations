module
public import R604.ActualFarStepFormula

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def cadFarFormationFormula {M m n p:ℕ}
    (B:SAExpr (AffineColumnParameters m n+5))
    (Y:Fin m→MvPolynomial (Fin M) ℝ)(a c:MvPolynomial (Fin M) ℝ)
    (X:Fin n→MvPolynomial (Fin M) ℝ)
    (U V:Fin p→Fin n→MvPolynomial (Fin M) ℝ)
    (α:Fin p→Fin p→MvPolynomial (Fin M) ℝ)(q:Fin p→MvPolynomial (Fin M) ℝ)
    (W:Fin (p+1)→Fin n→MvPolynomial (Fin M) ℝ):SAExpr M:=
  .conj
    (SAExpr.fixedAll (fun i=>.conj (cadCanonicalDualFormula U i (V i) (α i))
      (B.subst (cadFarWitnessSubst Y (V i) (-cadInnerProductPolynomial (V i) X) ![a,c,a,c,q i]))))
    (.conj
      (cadVectorEqualFormula (W 0) (fun k=>X k+∑i:Fin p,q i*U i k))
      (SAExpr.fixedAll (fun i=>cadVectorEqualFormula (W i.succ) (U i))))

theorem cadFarFormationFormula_exact {M m n p:ℕ}
    (B:SAExpr (AffineColumnParameters m n+5))
    (Y:Fin m→MvPolynomial (Fin M) ℝ)(a c:MvPolynomial (Fin M) ℝ)
    (X:Fin n→MvPolynomial (Fin M) ℝ)
    (U V:Fin p→Fin n→MvPolynomial (Fin M) ℝ)
    (α:Fin p→Fin p→MvPolynomial (Fin M) ℝ)(q:Fin p→MvPolynomial (Fin M) ℝ)
    (W:Fin (p+1)→Fin n→MvPolynomial (Fin M) ℝ)(x:Ambient M):
    (cadFarFormationFormula B Y a c X U V α q W).holds x↔
      (∀i:Fin p,
        cadVectorEval (V i) x=farBasisLinearMap (fun j=>cadVectorEval (U j) x) (fun j=>saEval (α i j) x)∧
        (∀j:Fin p,⟪cadVectorEval (U j) x,cadVectorEval (V i) x⟫_ℝ=if i=j then 1 else 0)∧
        B.holds (cadTuplePoint (cadAffineParameterPoint (cadVectorEval Y x) (cadVectorEval (V i) x)
          (-⟪cadVectorEval (V i) x,cadVectorEval X x⟫_ℝ))
          ![saEval a x,saEval c x,saEval a x,saEval c x,saEval (q i) x]))∧
      cadVectorEval (W 0) x=cadVectorEval X x+∑i:Fin p,saEval (q i) x • cadVectorEval (U i) x∧
      (∀i:Fin p,cadVectorEval (W i.succ) x=cadVectorEval (U i) x):=by
  unfold cadFarFormationFormula
  simp only [SAExpr.holds,SAExpr.fixedAll_exact,cadCanonicalDualFormula_exact,SAExpr.subst_holds,cadFarWitnessSubst_eval,
    cadVectorEqualFormula_exact]
  have hTuple:∀i:Fin p,(fun j=>saEval (![a,c,a,c,q i] j) x)=
      ![saEval a x,saEval c x,saEval a x,saEval c x,saEval (q i) x]:=by
    intro i;funext j;fin_cases j <;> rfl
  have hMid:cadVectorEval (fun k=>X k+∑i:Fin p,q i*U i k) x=
      cadVectorEval X x+∑i:Fin p,saEval (q i) x • cadVectorEval (U i) x:=by
    ext k
    simp [cadVectorEval,saEval,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply]
  rw [hMid]
  simp only [hTuple,show ∀i:Fin p,saEval (-cadInnerProductPolynomial (V i) X) x=
    -⟪cadVectorEval (V i) x,cadVectorEval X x⟫_ℝ from fun i=>by
      rw [show saEval (-cadInnerProductPolynomial (V i) X) x= -saEval (cadInnerProductPolynomial (V i) X) x from by simp [saEval],
        cadInnerProductPolynomial_eval],and_assoc]

def cadFarFormationBudget (n p E:ℕ):ℕ:=
  10+(p+1)*(10+6*n+6*p+2*E)

theorem cadFarFormationFormula_bound {M m n p E:ℕ}
    (B:SAExpr (AffineColumnParameters m n+5))(hBS:B.size≤E)(hBD:B.degree≤E)
    (Y:Fin m→MvPolynomial (Fin M) ℝ)(a c:MvPolynomial (Fin M) ℝ)
    (X:Fin n→MvPolynomial (Fin M) ℝ)
    (U V:Fin p→Fin n→MvPolynomial (Fin M) ℝ)
    (α:Fin p→Fin p→MvPolynomial (Fin M) ℝ)(q:Fin p→MvPolynomial (Fin M) ℝ)
    (W:Fin (p+1)→Fin n→MvPolynomial (Fin M) ℝ)
    (hY:∀i,(Y i).totalDegree≤1)(ha:a.totalDegree≤1)(hc:c.totalDegree≤1)
    (hX:∀i,(X i).totalDegree≤1)(hU:∀i k,(U i k).totalDegree≤1)(hV:∀i k,(V i k).totalDegree≤1)
    (hα:∀i j,(α i j).totalDegree≤1)(hq:∀i,(q i).totalDegree≤1)(hW:∀i k,(W i k).totalDegree≤1):
    (cadFarFormationFormula B Y a c X U V α q W).size≤cadFarFormationBudget n p E∧
    (cadFarFormationFormula B Y a c X U V α q W).degree≤cadFarFormationBudget n p E:=by
  let D:=4+3*n+3*p+2*E
  have hG:∀i:Fin p,
      ((cadCanonicalDualFormula U i (V i) (α i)).conj
      (B.subst (cadFarWitnessSubst Y (V i) (-cadInnerProductPolynomial (V i) X) ![a,c,a,c,q i]))).size≤D∧
      ((cadCanonicalDualFormula U i (V i) (α i)).conj
      (B.subst (cadFarWitnessSubst Y (V i) (-cadInnerProductPolynomial (V i) X) ![a,c,a,c,q i]))).degree≤D:=by
    intro i
    have H:=cadCanonicalDualFormula_bound U i (V i) (α i) hU (hV i) (hα i)
    have hSub:=cadFarWitnessSubst_degree (L:=2) Y (V i) (-cadInnerProductPolynomial (V i) X)
      ![a,c,a,c,q i] (fun j=>(hY j).trans (by decide)) (fun j=>(hV i j).trans (by decide))
      (by simpa using cadInnerProductPolynomial_degree (V i) X (hV i) hX)
      (by intro j;fin_cases j <;> simp_all <;> have hh:=hq i <;> omega)
    have hB:=SAExpr.subst_degree _ hSub B
    simp only [SAExpr.size,SAExpr.subst_size,SAExpr.degree,max_le_iff]
    dsimp [D]
    refine ⟨by omega,by omega,?_⟩
    exact hB.trans ((Nat.mul_le_mul_right 2 hBD).trans (by omega))
  have H:=SAExpr.fixedAll_bound _ hG
  have hM:∀k,(X k+∑i:Fin p,q i*U i k).totalDegree≤2:=by
    intro k
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le ((hX k).trans (by decide))
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    exact (MvPolynomial.totalDegree_mul _ _).trans (by have h1:=hq i;have h2:=hU i k;omega)
  have HM:=cadVectorEqualFormula_bound (W 0) _ (fun k=>(hW 0 k).trans (by decide)) hM
  have HR:=SAExpr.fixedAll_bound (D:=1+2*n) (fun i=>cadVectorEqualFormula (W i.succ) (U i)) (by
    intro i
    have H':=cadVectorEqualFormula_bound (W i.succ) (U i) (hW i.succ) (hU i)
    exact ⟨H'.1,H'.2.trans (by omega)⟩)
  simp only [Fintype.card_fin] at H HR
  simp only [cadFarFormationFormula,SAExpr.size,SAExpr.degree,max_le_iff]
  dsimp [D] at H
  unfold cadFarFormationBudget
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [H.1,H.2,HM.1,HM.2,HR.1,HR.2]

end
end R604
