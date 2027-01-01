module
public import R604.ActualCADComplexRootMultiplicity

@[expose] public section
namespace R604
open Polynomial
open scoped Classical
noncomputable section

def cadSpecializedComplexPolynomial {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)
    (i:CADDerivativeIndex s D) (x:Ambient n):ℂ[X]:=
  (parameterPolynomialSpecialize (cadProjectedDerivative F i) x).map (algebraMap ℝ ℂ)

theorem cadSpecializedComplexPolynomial_degree {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(i:CADDerivativeIndex s D)(x:Ambient n):
    (cadSpecializedComplexPolynomial F i x).natDegree=
      (parameterPolynomialSpecialize (cadProjectedDerivative F i) x).natDegree:=by
  unfold cadSpecializedComplexPolynomial
  exact Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective _

theorem cadSpecializedComplexPolynomial_zero_iff {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(i:CADDerivativeIndex s D)(x:Ambient n):
    cadSpecializedComplexPolynomial F i x=0↔
      parameterPolynomialSpecialize (cadProjectedDerivative F i) x=0:=by
  unfold cadSpecializedComplexPolynomial
  exact Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective

theorem cadComplexRoot_interCard_constancy {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    {x y:Ambient n}(h:CADSameProjectionZeroPattern (D:=D) F x y)
    (i j:CADDerivativeIndex s D)
    (hi:parameterPolynomialSpecialize (cadProjectedDerivative F i) x≠0)
    (hj:parameterPolynomialSpecialize (cadProjectedDerivative F j) x≠0):
    ((cadSpecializedComplexPolynomial F i x).roots∩
      (cadSpecializedComplexPolynomial F j x).roots).card=
    ((cadSpecializedComplexPolynomial F i y).roots∩
      (cadSpecializedComplexPolynomial F j y).roots).card:=by
  have hi' := (cadProjectedDerivative_degree_constancy F hF h i).1
  have hj' := (cadProjectedDerivative_degree_constancy F hF h j).1
  have hi0:parameterPolynomialSpecialize (cadProjectedDerivative F i) y≠0:=fun H=>hi (hi'.mpr H)
  have hj0:parameterPolynomialSpecialize (cadProjectedDerivative F j) y≠0:=fun H=>hj (hj'.mpr H)
  have hxi:cadSpecializedComplexPolynomial F i x≠0:=fun H=>hi ((cadSpecializedComplexPolynomial_zero_iff F i x).mp H)
  have hxj:cadSpecializedComplexPolynomial F j x≠0:=fun H=>hj ((cadSpecializedComplexPolynomial_zero_iff F j x).mp H)
  have hyi:cadSpecializedComplexPolynomial F i y≠0:=fun H=>hi0 ((cadSpecializedComplexPolynomial_zero_iff F i y).mp H)
  have hyj:cadSpecializedComplexPolynomial F j y≠0:=fun H=>hj0 ((cadSpecializedComplexPolynomial_zero_iff F j y).mp H)
  rw [euclidean_gcd_complex_roots_card _ _ hxi hxj,euclidean_gcd_complex_roots_card _ _ hyi hyj]
  unfold cadSpecializedComplexPolynomial
  rw [euclidean_gcd_degree_map _ _ _ hi,euclidean_gcd_degree_map _ _ _ hi0]
  exact cadProjectedDerivative_gcd_degree_constancy F hF h i j hi hj

theorem cadComplexRoot_nextDerivative {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(i:CADDerivativeIndex s D)(hi:i.2.val<D)
    (x:Ambient n):
    cadSpecializedComplexPolynomial (D:=D) F (i.1,⟨i.2.val+1,by omega⟩) x=
      (cadSpecializedComplexPolynomial F i x).derivative:=by
  unfold cadSpecializedComplexPolynomial parameterPolynomialSpecialize cadProjectedDerivative
  rw [Function.iterate_succ_apply',Polynomial.derivative_map,Polynomial.derivative_map]

theorem cadComplexRoot_distinctCard_constancy {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    {x y:Ambient n}(h:CADSameProjectionZeroPattern (D:=D) F x y)
    (i:CADDerivativeIndex s D):
    (cadSpecializedComplexPolynomial F i x).roots.toFinset.card=
      (cadSpecializedComplexPolynomial F i y).roots.toFinset.card:=by
  have hp:=cadProjectedDerivative_degree_constancy F hF h i
  have hdeg:(cadSpecializedComplexPolynomial F i x).natDegree=
      (cadSpecializedComplexPolynomial F i y).natDegree:=by
    rw [cadSpecializedComplexPolynomial_degree,cadSpecializedComplexPolynomial_degree]
    exact hp.2
  by_cases hD:(cadSpecializedComplexPolynomial F i x).natDegree=0
  · have hY:(cadSpecializedComplexPolynomial F i y).natDegree=0:=hdeg.symm.trans hD
    have hx0 :(cadSpecializedComplexPolynomial F i x).roots=0:=by
      apply Multiset.card_eq_zero.mp
      rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots,hD]
    have hy0 :(cadSpecializedComplexPolynomial F i y).roots=0:=by
      apply Multiset.card_eq_zero.mp
      rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots,hY]
    rw [hx0,hy0]
  · have hNY:0<(cadSpecializedComplexPolynomial F i y).natDegree:=by omega
    have hNX:0<(cadSpecializedComplexPolynomial F i x).natDegree:=by omega
    rw [complex_distinct_root_card _ hNX,complex_distinct_root_card _ hNY,hdeg]
    have hBase:(parameterPolynomialSpecialize (cadProjectedDerivative F i) x).natDegree>0:=by
      rw [←cadSpecializedComplexPolynomial_degree];exact hNX
    have hUpper:(cadProjectedDerivative F i).natDegree≤D-i.2.val:=by
      unfold cadProjectedDerivative
      exact (Polynomial.natDegree_iterate_derivative _ _).trans
        (Nat.sub_le_sub_right ((splitLastPolynomial_natDegree (F i.1)).trans (hF i.1)) _)
    have hSpec:(parameterPolynomialSpecialize (cadProjectedDerivative F i) x).natDegree≤
      (cadProjectedDerivative F i).natDegree:=Polynomial.natDegree_map_le
    have hi:i.2.val<D:=by omega
    let j:CADDerivativeIndex s D:=(i.1,⟨i.2.val+1,by omega⟩)
    have Hx:cadSpecializedComplexPolynomial F j x=(cadSpecializedComplexPolynomial F i x).derivative:=
      cadComplexRoot_nextDerivative F i hi x
    have Hy:cadSpecializedComplexPolynomial F j y=(cadSpecializedComplexPolynomial F i y).derivative:=
      cadComplexRoot_nextDerivative F i hi y
    have hi0:parameterPolynomialSpecialize (cadProjectedDerivative F i) x≠0:=by
      intro H
      rw [H] at hBase
      simp at hBase
    have hj0:parameterPolynomialSpecialize (cadProjectedDerivative F j) x≠0:=by
      intro H
      have H0:cadSpecializedComplexPolynomial F j x=0:=(cadSpecializedComplexPolynomial_zero_iff F j x).mpr H
      rw [Hx] at H0
      exact (Polynomial.derivative_ne_zero.mpr hD) H0
    have hPair:=cadComplexRoot_interCard_constancy F hF h i j hi0 hj0
    rw [Hx,Hy] at hPair
    have hPX:cadSpecializedComplexPolynomial F i x≠0:=fun H=>hi0 ((cadSpecializedComplexPolynomial_zero_iff F i x).mp H)
    have hPY:cadSpecializedComplexPolynomial F i y≠0:=by
      intro H
      rw [H] at hNY
      simp at hNY
    rw [euclidean_gcd_complex_roots_card _ _ hPX (Polynomial.derivative_ne_zero.mpr hD),
        euclidean_gcd_complex_roots_card _ _ hPY (Polynomial.derivative_ne_zero.mpr hNY.ne')] at hPair
    rw [hPair]

end
end R604
