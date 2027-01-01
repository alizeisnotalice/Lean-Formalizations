module
public import R604.ActualParameterRationalPolynomial
public import Mathlib.Algebra.Polynomial.CoeffList

@[expose] public section
namespace R604
open Polynomial
noncomputable section

def rationalPolynomialCoeff {n:ℕ}(P:ParameterRationalPolynomial n)(i:ℕ):ParameterRational n:=
  P.getD i (ParameterRational.ofPolynomial 0)

theorem rationalPolynomialCoeff_valid {n:ℕ}(P:ParameterRationalPolynomial n)(i:ℕ)
    (x:Ambient n)(hP:P.valid x):(rationalPolynomialCoeff P i).valid x:=by
  unfold rationalPolynomialCoeff
  rw [List.getD_eq_getElem?_getD]
  by_cases h:i<P.length
  · simp only [List.getElem?_eq_getElem h,Option.getD_some]
    exact hP _ (List.getElem_mem h)
  · have hn:P[i]?=none:=List.getElem?_eq_none (by omega)
    rw [hn,Option.getD_none]
    exact ParameterRational.ofPolynomial_valid _ _

theorem rationalPolynomial_value_coeffList {n:ℕ}(P:ParameterRationalPolynomial n)(x:Ambient n):
    P.value x=Polynomial.ofCoeffList (P.map (fun r=>r.value x)):=by
  induction P with
  | nil=>simp [ParameterRationalPolynomial.value]
  | cons r rs ih=>simp [ParameterRationalPolynomial.value,Polynomial.ofCoeffList_cons,ih]

theorem rationalPolynomialCoeff_value {n:ℕ}(P:ParameterRationalPolynomial n)(i:ℕ)(x:Ambient n):
    (rationalPolynomialCoeff P i).value x=(P.value x).coeff i:=by
  rw [rationalPolynomial_value_coeffList,Polynomial.coeff_ofCoeffList]
  unfold rationalPolynomialCoeff
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases h:P[i]? <;> simp [ParameterRational.ofPolynomial_value,saEval]

def rationalPolynomialCancel {n:ℕ}(P Q:ParameterRationalPolynomial n)(k m:ℕ):ParameterRationalPolynomial n:=
  rationalPolynomialAdd P
    (rationalPolynomialShift (k-m)
      (rationalPolynomialScale ((rationalPolynomialCoeff P k).mul (rationalPolynomialCoeff Q m).inv).neg Q))

/-- Exact denominator-preserving Euclidean cancellation of the top
coefficient, for a chosen degree branch with nonzero divisor leading
coefficient. This is a genuine parameter expression, not a numerical
test or an assumed remainder oracle. -/
theorem rationalPolynomialCancel_correct {n:ℕ}(P Q:ParameterRationalPolynomial n)(k m:ℕ)
    (x:Ambient n)(hP:P.valid x)(hQ:Q.valid x)(hkm:m≤k)
    (hDp:(P.value x).degree≤k)(hDq:(Q.value x).degree≤m)
    (hQm:(Q.value x).coeff m≠0):
    (rationalPolynomialCancel P Q k m).valid x ∧
      (rationalPolynomialCancel P Q k m).value x=
        P.value x-C ((P.value x).coeff k/(Q.value x).coeff m)*X^(k-m)*Q.value x ∧
      ((rationalPolynomialCancel P Q k m).value x).degree<k:=by
  let a:=((rationalPolynomialCoeff P k).mul (rationalPolynomialCoeff Q m).inv).neg
  have ha:a.valid x:=by
    have hI:(rationalPolynomialCoeff Q m).inv.valid x:=
      ParameterRational.inv_valid _ _ (by simpa [rationalPolynomialCoeff_value] using hQm)
    exact ParameterRational.mul_valid _ _ _ (rationalPolynomialCoeff_valid _ _ _ hP) hI
  have hV:a.value x= -((P.value x).coeff k/(Q.value x).coeff m):=by
    simp [a,ParameterRational.neg_value,ParameterRational.mul_value,
      ParameterRational.inv_value,rationalPolynomialCoeff_value,div_eq_mul_inv]
  have hS:=rationalPolynomialScale_valid a Q x ha hQ
  have hSh:=rationalPolynomialShift_valid (k-m) (rationalPolynomialScale a Q) x hS
  have hVal:(rationalPolynomialCancel P Q k m).value x=
        P.value x-C ((P.value x).coeff k/(Q.value x).coeff m)*X^(k-m)*Q.value x:=by
    change (rationalPolynomialAdd P (rationalPolynomialShift (k-m)
      (rationalPolynomialScale a Q))).value x=_
    rw [rationalPolynomialAdd_value _ _ _ hP hSh,rationalPolynomialShift_value,
      rationalPolynomialScale_value,hV,map_neg]
    ring
  refine ⟨rationalPolynomialAdd_valid _ _ _ hP hSh,hVal,?_⟩
  rw [hVal,Polynomial.degree_lt_iff_coeff_zero]
  intro i hi
  rw [Polynomial.coeff_sub,mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul']
  have hIK : k - m ≤ i := by omega
  simp only [if_pos hIK]
  by_cases h:i=k
  · subst i
    have hm : k - (k - m) = m := by omega
    rw [hm,div_mul_cancel₀ _ hQm,sub_self]
  · have hip : k < i := by omega
    have hiq : m < i - (k - m) := by omega
    rw [(Polynomial.degree_le_iff_coeff_zero _ _).mp hDp i (by exact_mod_cast hip),
      (Polynomial.degree_le_iff_coeff_zero _ _).mp hDq (i-(k-m)) (by exact_mod_cast hiq),mul_zero,sub_zero]

end
end R604
