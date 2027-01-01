module
public import R604.ActualFixedFormulaAssembly
public import R604.ActualFarCanonicalDual

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def cadVectorEval {M n:ℕ}(P:Fin n→MvPolynomial (Fin M) ℝ)(x:Ambient M):Ambient n:=
  WithLp.toLp 2 (fun i=>saEval (P i) x)

def cadLinearRepresentationFormula {M n p:ℕ}
    (X:Fin n→MvPolynomial (Fin M) ℝ)(U:Fin p→Fin n→MvPolynomial (Fin M) ℝ)
    (a:Fin p→MvPolynomial (Fin M) ℝ):SAExpr M:=
  SAExpr.fixedAll (fun i=>.eqZero (X i-∑j:Fin p,a j*U j i))

theorem cadLinearRepresentationFormula_exact {M n p:ℕ}
    (X:Fin n→MvPolynomial (Fin M) ℝ)(U:Fin p→Fin n→MvPolynomial (Fin M) ℝ)
    (a:Fin p→MvPolynomial (Fin M) ℝ)(x:Ambient M):
    (cadLinearRepresentationFormula X U a).holds x↔
      cadVectorEval X x=∑j:Fin p,saEval (a j) x • cadVectorEval (U j) x:=by
  unfold cadLinearRepresentationFormula
  rw [SAExpr.fixedAll_exact]
  constructor
  · intro h
    ext i
    have H:=h i
    change saEval (X i-∑j:Fin p,a j*U j i) x=0 at H
    simp only [saEval,map_sub,map_sum,map_mul,sub_eq_zero] at H
    simpa [cadVectorEval,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,saEval] using H
  · intro h i
    have H:=congrArg (fun v:Ambient n=>v i) h
    change saEval (X i-∑j:Fin p,a j*U j i) x=0
    simp only [saEval,map_sub,map_sum,map_mul,sub_eq_zero]
    simpa [cadVectorEval,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,saEval] using H

theorem cadLinearRepresentationFormula_bound {M n p:ℕ}
    (X:Fin n→MvPolynomial (Fin M) ℝ)(U:Fin p→Fin n→MvPolynomial (Fin M) ℝ)
    (a:Fin p→MvPolynomial (Fin M) ℝ)
    (hX:∀i,(X i).totalDegree≤2)(hU:∀j i,(U j i).totalDegree≤1)(ha:∀j,(a j).totalDegree≤1):
    (cadLinearRepresentationFormula X U a).size≤1+3*n∧
    (cadLinearRepresentationFormula X U a).degree≤2:=by
  unfold cadLinearRepresentationFormula
  have H:=SAExpr.fixedAll_bound (fun i=>.eqZero (X i-∑j:Fin p,a j*U j i)) (D:=2) (by
    intro i
    refine ⟨by simp [SAExpr.size],?_⟩
    change (X i-∑j:Fin p,a j*U j i).totalDegree≤2
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le (hX i)
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    exact (MvPolynomial.totalDegree_mul _ _).trans (by have H1:=ha j;have H2:=hU j i;omega))
  simpa [mul_comm] using H

def cadInnerProductPolynomial {M n:ℕ}(P Q:Fin n→MvPolynomial (Fin M) ℝ):MvPolynomial (Fin M) ℝ:=
  ∑i:Fin n,P i*Q i

theorem cadInnerProductPolynomial_eval {M n:ℕ}(P Q:Fin n→MvPolynomial (Fin M) ℝ)(x:Ambient M):
    saEval (cadInnerProductPolynomial P Q) x=⟪cadVectorEval P x,cadVectorEval Q x⟫_ℝ:=by
  simp [cadInnerProductPolynomial,saEval,cadVectorEval,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]

theorem cadInnerProductPolynomial_degree {M n:ℕ}(P Q:Fin n→MvPolynomial (Fin M) ℝ)
    (hP:∀i,(P i).totalDegree≤1)(hQ:∀i,(Q i).totalDegree≤1):
    (cadInnerProductPolynomial P Q).totalDegree≤2:=by
  unfold cadInnerProductPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  exact (MvPolynomial.totalDegree_mul _ _).trans (by have h1:=hP i;have h2:=hQ i;omega)

def cadCanonicalDualFormula {M n p:ℕ}
    (U:Fin p→Fin n→MvPolynomial (Fin M) ℝ)(i:Fin p)
    (V:Fin n→MvPolynomial (Fin M) ℝ)(a:Fin p→MvPolynomial (Fin M) ℝ):SAExpr M:=
  .conj (cadLinearRepresentationFormula V U a)
    (SAExpr.fixedAll (fun j=>.eqZero (cadInnerProductPolynomial (U j) V-MvPolynomial.C (if i=j then 1 else 0))))

theorem cadCanonicalDualFormula_exact {M n p:ℕ}
    (U:Fin p→Fin n→MvPolynomial (Fin M) ℝ)(i:Fin p)
    (V:Fin n→MvPolynomial (Fin M) ℝ)(a:Fin p→MvPolynomial (Fin M) ℝ)(x:Ambient M):
    (cadCanonicalDualFormula U i V a).holds x↔
      cadVectorEval V x=farBasisLinearMap (fun j=>cadVectorEval (U j) x) (fun j=>saEval (a j) x)∧
        ∀j:Fin p,⟪cadVectorEval (U j) x,cadVectorEval V x⟫_ℝ=if i=j then 1 else 0:=by
  unfold cadCanonicalDualFormula
  simp only [SAExpr.holds,cadLinearRepresentationFormula_exact,SAExpr.fixedAll_exact]
  change _∧(∀j,saEval (cadInnerProductPolynomial (U j) V-MvPolynomial.C (if i=j then 1 else 0)) x=0)↔_
  have H:∀j:Fin p,saEval (cadInnerProductPolynomial (U j) V-MvPolynomial.C (if i=j then 1 else 0)) x=0↔
      ⟪cadVectorEval (U j) x,cadVectorEval V x⟫_ℝ=if i=j then 1 else 0:=by
    intro j
    rw [show saEval (cadInnerProductPolynomial (U j) V-MvPolynomial.C (if i=j then 1 else 0)) x=
      saEval (cadInnerProductPolynomial (U j) V) x-(if i=j then 1 else 0) from by simp [saEval],sub_eq_zero,cadInnerProductPolynomial_eval]
  simp only [H]
  rfl

theorem cadCanonicalDualFormula_bound {M n p:ℕ}
    (U:Fin p→Fin n→MvPolynomial (Fin M) ℝ)(i:Fin p)
    (V:Fin n→MvPolynomial (Fin M) ℝ)(a:Fin p→MvPolynomial (Fin M) ℝ)
    (hU:∀j k,(U j k).totalDegree≤1)(hV:∀k,(V k).totalDegree≤1)(ha:∀j,(a j).totalDegree≤1):
    (cadCanonicalDualFormula U i V a).size≤3+3*n+3*p∧(cadCanonicalDualFormula U i V a).degree≤2:=by
  have H:=cadLinearRepresentationFormula_bound V U a (fun k=>(hV k).trans (by decide)) hU ha
  have H':=SAExpr.fixedAll_bound (D:=2)
    (fun j:Fin p=>.eqZero (cadInnerProductPolynomial (U j) V-MvPolynomial.C (if i=j then 1 else 0))) (by
      intro j
      refine ⟨by simp [SAExpr.size],?_⟩
      change (cadInnerProductPolynomial (U j) V-MvPolynomial.C (if i=j then 1 else 0)).totalDegree≤2
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (cadInnerProductPolynomial_degree _ _ (hU j) hV) (by by_cases h:i=j <;> simp [h])))
  unfold cadCanonicalDualFormula
  simp only [SAExpr.size,SAExpr.degree,max_le_iff]
  rw [Fintype.card_fin] at H'
  exact ⟨by omega,H.2,H'.2⟩

end
end R604
