module
public import R604.ActualFarWitnessFormula

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem farBaseMid_degree {m n b:ℕ}:
    (farBaseMid (m:=m) (n:=n) (b:=b)).totalDegree≤1:=by
  unfold farBaseMid
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (by simp [farBaseL,farBaseR])

def cadFarWitnessBudgetPoly (n b:ℕ):ℕ[X]:=
  10+Polynomial.C (b+1)*(Polynomial.X+1)+Polynomial.C (2*n+2)+
    Polynomial.C (b+1)*(Polynomial.C (10+(b+1)*(10+6*n+6*b))+Polynomial.C (2*(b+1))*Polynomial.X+1)+Polynomial.X

theorem cadFarWitnessFormula_bound {m n b E:ℕ}(A:ℕ→SAExpr ((m+1)+n))
    (B:ℕ→SAExpr (AffineColumnParameters m n+5))
    (hA:∀j≤b,(A j).size≤E∧(A j).degree≤E)(hB:∀j≤b,(B j).size≤E∧(B j).degree≤E):
    (cadFarWitnessFormula (b:=b) A B).size≤(cadFarWitnessBudgetPoly n b).eval E∧
    (cadFarWitnessFormula (b:=b) A B).degree≤(cadFarWitnessBudgetPoly n b).eval E:=by
  have HA:=SAExpr.fixedAll_bound (D:=E)
    (fun k:Fin (b+1)=>(A (b-k.val)).subst
      (cadColumnSubst (farBaseY (m:=m) (n:=n) (b:=b)) farBaseMid (farNamedMid (m:=m+2) k))) (by
      intro k
      have H' := hA (b-k.val) (Nat.sub_le ..)
      have hSub:=cadColumnSubst_degree (L:=1) (farBaseY (m:=m) (n:=n) (b:=b)) farBaseMid
        (farNamedMid (m:=m+2) k) (by intro i;simp [farBaseY]) farBaseMid_degree
        (fun i=>namedCoordinate_degree _)
      exact ⟨by simpa [SAExpr.subst_size] using H'.1,
        (SAExpr.subst_degree _ hSub _).trans (by simpa using H'.2)⟩)
  have H0:=cadVectorEqualFormula_bound (farNamedBasis (m:=m+2) (n:=n) (0:Fin (b+1)) 0) (farNamedMid (m:=m+2) 0)
    (L:=1) (fun i=>namedCoordinate_degree _) (fun i=>namedCoordinate_degree _)
  have HB:=SAExpr.fixedAll_bound (D:=cadFarFormationBudget n b E)
    (fun k:Fin b=>cadFarFormationFormula (B (b-(k.val+1))) (farBaseY (m:=m) (n:=n) (b:=b)) farBaseL farBaseR
      (farNamedMid (m:=m+2) k.succ)
      (farNamedBasis (m:=m+2) k.castSucc) (farNamedDual (m:=m+2) k)
      (farNamedAlpha (m:=m+2) k) (farNamedChoice (m:=m+2) k) (farNamedBasis (m:=m+2) k.succ)) (by
      intro k
      have hB':=hB (b-(k.val+1)) (Nat.sub_le ..)
      have H:=cadFarFormationFormula_bound (B (b-(k.val+1))) hB'.1 hB'.2
        (farBaseY (m:=m) (n:=n) (b:=b)) farBaseL farBaseR (farNamedMid (m:=m+2) k.succ)
        (farNamedBasis (m:=m+2) k.castSucc) (farNamedDual (m:=m+2) k)
        (farNamedAlpha (m:=m+2) k) (farNamedChoice (m:=m+2) k) (farNamedBasis (m:=m+2) k.succ)
        (by intro i;simp [farBaseY]) (by simp [farBaseL]) (by simp [farBaseR])
        (fun i=>namedCoordinate_degree _) (fun i j=>namedCoordinate_degree _) (fun i j=>namedCoordinate_degree _)
        (fun i j=>namedCoordinate_degree _) (fun i=>namedCoordinate_degree _) (fun i j=>namedCoordinate_degree _)
      have hk:k.val+1≤b:=by omega
      have hCost:cadFarFormationBudget n (k.val+1) E≤cadFarFormationBudget n b E:=by
        unfold cadFarFormationBudget
        gcongr
      exact ⟨H.1.trans hCost,H.2.trans hCost⟩)
  simp only [Fintype.card_fin] at HA HB
  simp only [cadFarWitnessFormula,SAExpr.size,SAExpr.degree,max_le_iff]
  simp only [cadFarWitnessBudgetPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_natCast]
  have hCost:cadFarFormationBudget n b E=10+(b+1)*(10+6*n+6*b)+2*(b+1)*E:=by unfold cadFarFormationBudget;ring
  rw [hCost] at HB
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [HA.1,HA.2,H0.1,H0.2,HB.1,HB.2]

end
end R604
