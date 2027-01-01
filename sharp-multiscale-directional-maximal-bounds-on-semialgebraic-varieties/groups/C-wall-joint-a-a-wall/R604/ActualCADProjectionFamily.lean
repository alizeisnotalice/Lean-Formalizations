module
public import R604.ActualGramProjectionComplexity
public import R604.ActualSplitDegreeBounds

@[expose] public section
namespace R604
open Polynomial
open scoped Matrix Classical
noncomputable section

abbrev CADDerivativeIndex (s D:ℕ) := Fin s × Fin (D+1)
abbrev CADProjectionIndex (s D:ℕ):=
  (CADDerivativeIndex s D × Fin (D+1)) ⊕
  (CADDerivativeIndex s D × CADDerivativeIndex s D × Fin (D+1) ×
    Fin (D+1) × Fin (2*D+1))

def cadProjectedDerivative {n s D:ℕ}(F:Fin s→MvPolynomial (Fin (n+1)) ℝ)
    (i:CADDerivativeIndex s D):ParameterPolynomial n :=
  (Polynomial.derivative^[i.2.val]) (splitLastPolynomial (F i.1))

def cadProjectionFamily {n s D:ℕ}(F:Fin s→MvPolynomial (Fin (n+1)) ℝ)
    (i:CADProjectionIndex s D):MvPolynomial (Fin n) ℝ :=
  match i with
  | .inl (j,k)=>(cadProjectedDerivative F j).coeff k.val
  | .inr (j,l,m,d,k)=>actualGramProjectionCoefficient
      (cadProjectedDerivative F j) (cadProjectedDerivative F l) m.val d.val k.val

theorem cadProjectionFamily_card (s D:ℕ) :
    Fintype.card (CADProjectionIndex s D)=
       s*(D+1)*(D+1) + (s*(D+1))^2*(D+1)^2*(2*D+1):=by
  simp [Fintype.card_sum,Fintype.card_prod,pow_two]
  ring

theorem cadProjectedDerivative_natDegree {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (i:CADDerivativeIndex s D): (cadProjectedDerivative F i).natDegree≤D:=by
  unfold cadProjectedDerivative
  apply (Polynomial.natDegree_iterate_derivative _ _).trans
  exact (Nat.sub_le _ _).trans ((splitLastPolynomial_natDegree (F i.1)).trans (hF i.1))

theorem cadProjectedDerivative_coeff_degree {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (i:CADDerivativeIndex s D)(k:ℕ):
    ((cadProjectedDerivative F i).coeff k).totalDegree≤D:=by
  unfold cadProjectedDerivative
  rw [Polynomial.coeff_iterate_derivative,nsmul_eq_mul]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  have hc : (((k+i.2.val).descFactorial i.2.val : ℕ):MvPolynomial (Fin n) ℝ).totalDegree=0 := by
    rw [←map_natCast (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ)]
    exact MvPolynomial.totalDegree_C _
  rw [hc,zero_add]
  by_cases h:(splitLastPolynomial (F i.1)).coeff (k+i.2.val)=0
  · simp [h]
  · have hD:=splitLastPolynomial_coeff_degree (F i.1) (k+i.2.val) h
    exact (Nat.le_add_right _ _).trans (hD.trans (hF i.1))

theorem cadProjectionFamily_degree {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (i:CADProjectionIndex s D):
    (cadProjectionFamily F i).totalDegree≤4*D^2:=by
  cases i with
  | inl w=>
    obtain ⟨j,k⟩:=w
    change ((cadProjectedDerivative F j).coeff k.val).totalDegree≤_
    apply (cadProjectedDerivative_coeff_degree F hF j k.val).trans
    cases D <;> nlinarith
  | inr w=>
    obtain ⟨j,l,m,d,k⟩:=w
    change (actualGramProjectionCoefficient _ _ m.val d.val k.val).totalDegree≤_
    apply (actualGramProjectionCoefficient_degree _ _ _ _ D _
      (cadProjectedDerivative_coeff_degree F hF j)
      (cadProjectedDerivative_coeff_degree F hF l)).trans
    have hmd:m.val+d.val≤2*D:=by omega
    calc
      _≤(2*D)*(2*D):=Nat.mul_le_mul_right _ hmd
      _=4*D^2:=by ring

theorem cadProjectedDerivative_specialized_natDegree {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (i:CADDerivativeIndex s D)(x:Ambient n):
    (parameterPolynomialSpecialize (cadProjectedDerivative F i) x).natDegree≤D:=by
  unfold parameterPolynomialSpecialize
  exact Polynomial.natDegree_map_le.trans (cadProjectedDerivative_natDegree F hF i)

end
end R604
