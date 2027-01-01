module
public import R604.ActualCADProjectionFamily

@[expose] public section
namespace R604
open Polynomial
open scoped Matrix Classical
noncomputable section

def CADSameProjectionZeroPattern {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ) (x y:Ambient n):Prop :=
  ∀i:CADProjectionIndex s D, saEval (cadProjectionFamily F i) x=0 ↔
    saEval (cadProjectionFamily F i) y=0

theorem cadProjectedDerivative_all_coeff_zeros_iff {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    {x y:Ambient n}(h:CADSameProjectionZeroPattern (D:=D) F x y)
    (i:CADDerivativeIndex s D)(k:ℕ):
    (parameterPolynomialSpecialize (cadProjectedDerivative F i) x).coeff k=0 ↔
    (parameterPolynomialSpecialize (cadProjectedDerivative F i) y).coeff k=0:=by
  by_cases hk:k≤D
  · let j:Fin (D+1):=⟨k,by omega⟩
    have H:=h (.inl (i,j))
    simpa [cadProjectionFamily,parameterPolynomialSpecialize,saEval,j] using H
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
           have H:=cadProjectedDerivative_specialized_natDegree F hF i x;omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
           have H:=cadProjectedDerivative_specialized_natDegree F hF i y;omega)]

theorem eq_zero_and_natDegree_of_same_coeff_zeros (p q:ℝ[X])
    (h:∀k,p.coeff k=0↔q.coeff k=0):
    (p=0↔q=0)∧p.natDegree=q.natDegree:=by
  have h0:(p=0↔q=0):=by
    constructor <;> intro H <;> apply Polynomial.ext <;> intro k
    · exact (h k).mp (by simp [H])
    · exact (h k).mpr (by simp [H])
  refine ⟨h0,?_⟩
  by_cases hp:p=0
  · simp [hp,h0.mp hp]
  have hq:q≠0:=fun H=>hp (h0.mpr H)
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    exact (h k).mpr (Polynomial.coeff_eq_zero_of_natDegree_lt hk)
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    exact (h k).mp (Polynomial.coeff_eq_zero_of_natDegree_lt hk)

theorem cadProjectedDerivative_degree_constancy {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    {x y:Ambient n}(h:CADSameProjectionZeroPattern (D:=D) F x y)
    (i:CADDerivativeIndex s D):
    let p:=parameterPolynomialSpecialize (cadProjectedDerivative F i) x
    let q:=parameterPolynomialSpecialize (cadProjectedDerivative F i) y
    (p=0↔q=0)∧p.natDegree=q.natDegree:=by
  exact eq_zero_and_natDegree_of_same_coeff_zeros _ _
    (cadProjectedDerivative_all_coeff_zeros_iff F hF h i)

theorem cadProjectedDerivative_gcd_degree_constancy {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    {x y:Ambient n}(h:CADSameProjectionZeroPattern (D:=D) F x y)
    (i j:CADDerivativeIndex s D)
    (hi:parameterPolynomialSpecialize (cadProjectedDerivative F i) x≠0)
    (hj:parameterPolynomialSpecialize (cadProjectedDerivative F j) x≠0):
    (EuclideanDomain.gcd (parameterPolynomialSpecialize (cadProjectedDerivative F i) x)
      (parameterPolynomialSpecialize (cadProjectedDerivative F j) x)).natDegree=
    (EuclideanDomain.gcd (parameterPolynomialSpecialize (cadProjectedDerivative F i) y)
      (parameterPolynomialSpecialize (cadProjectedDerivative F j) y)).natDegree:=by
  let p:=parameterPolynomialSpecialize (cadProjectedDerivative F i) x
  let q:=parameterPolynomialSpecialize (cadProjectedDerivative F j) x
  let p':=parameterPolynomialSpecialize (cadProjectedDerivative F i) y
  let q':=parameterPolynomialSpecialize (cadProjectedDerivative F j) y
  have hpi:=cadProjectedDerivative_degree_constancy F hF h i
  have hqj:=cadProjectedDerivative_degree_constancy F hF h j
  have hpi0:p'≠0:=fun H=>hi (hpi.1.mpr H)
  have hqj0:q'≠0:=fun H=>hj (hqj.1.mpr H)
  have hpD:p.natDegree≤D:=cadProjectedDerivative_specialized_natDegree F hF i x
  have hqD:q.natDegree≤D:=cadProjectedDerivative_specialized_natDegree F hF j x
  let m:Fin (D+1):=⟨p.natDegree,by omega⟩
  let d:Fin (D+1):=⟨q.natDegree,by omega⟩
  let S:=sylvester p q m.val d.val
  let T:=sylvester p' q' m.val d.val
  have H:∀k,((Sᵀ*S).charpoly.coeff k=0↔(Tᵀ*T).charpoly.coeff k=0):=by
    intro k
    by_cases hk:k≤2*D
    · let K:Fin (2*D+1):=⟨k,by omega⟩
      have H:=h (.inr (i,j,m,d,K))
      change saEval (actualGramProjectionCoefficient _ _ m.val d.val k) x=0 ↔
        saEval (actualGramProjectionCoefficient _ _ m.val d.val k) y=0 at H
      rw [actualGramProjectionCoefficient_specialize,
        actualGramProjectionCoefficient_specialize] at H
      exact H
    · have hN:m.val+d.val<k:=by
        dsimp [m,d]
        omega
      have hS:(Sᵀ*S).charpoly.natDegree<k:=by
        rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
        exact hN
      have hT:(Tᵀ*T).charpoly.natDegree<k:=by
        rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
        exact hN
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hS,
        Polynomial.coeff_eq_zero_of_natDegree_lt hT]
  have hR:=gram_rank_eq_of_charpoly_zero_pattern S T H
  have hA:=sylvester_gcd_nullity p q hi hj
  have hB:=sylvester_gcd_nullity p' q' hpi0 hqj0
  have hpd:p.natDegree=p'.natDegree:=hpi.2
  have hqd:q.natDegree=q'.natDegree:=hqj.2
  change S.rank=T.rank at hR
  change p.natDegree+q.natDegree-S.rank=(EuclideanDomain.gcd p q).natDegree at hA
  have hBT : T.rank=(sylvester p' q' p'.natDegree q'.natDegree).rank:=by
    dsimp [T,m,d]
    rw [hpd,hqd]
  rw [←hBT] at hB
  change (EuclideanDomain.gcd p q).natDegree=(EuclideanDomain.gcd p' q').natDegree
  omega

end
end R604
