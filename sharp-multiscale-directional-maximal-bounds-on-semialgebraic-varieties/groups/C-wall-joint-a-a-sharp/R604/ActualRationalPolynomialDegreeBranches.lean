module
public import R604.ActualRationalPolynomialRemainder

@[expose] public section
namespace R604
open Polynomial
noncomputable section

def rationalPolynomialValidExpr {n:ℕ}(P:ParameterRationalPolynomial n):SAExpr n:=
  match P with
  | []=>.truth
  | r::rs=>.conj r.validExpr (rationalPolynomialValidExpr rs)

theorem rationalPolynomialValidExpr_exact {n:ℕ}(P:ParameterRationalPolynomial n)(x:Ambient n):
    (rationalPolynomialValidExpr P).holds x↔P.valid x:=by
  induction P with
  | nil=>simp [rationalPolynomialValidExpr,SAExpr.holds,ParameterRationalPolynomial.valid]
  | cons r rs ih=>
    simp [rationalPolynomialValidExpr,SAExpr.holds,ParameterRational.validExpr_exact,ih,
      ParameterRationalPolynomial.valid]

theorem rationalPolynomial_coeff_zero_outside {n:ℕ}(P:ParameterRationalPolynomial n)(x:Ambient n)
    {i:ℕ}(hi:P.length ≤ i):(P.value x).coeff i=0:=by
  rw [rationalPolynomial_value_coeffList,Polynomial.coeff_ofCoeffList,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_eq_none hi]
  rfl

theorem rationalPolynomial_degree_lt_length {n:ℕ}(P:ParameterRationalPolynomial n)(x:Ambient n):
    (P.value x).degree < P.length:=by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  exact fun _ h=>rationalPolynomial_coeff_zero_outside P x h

def rationalPolynomialZeroUpper {n:ℕ}(P:ParameterRationalPolynomial n)(m:ℕ):ℕ → SAExpr n
  | 0=>.truth
  | k+1=>if m ≤ k then .conj (rationalPolynomialCoeff P k).zeroExpr (rationalPolynomialZeroUpper P m k)
    else .truth

theorem rationalPolynomialZeroUpper_exact {n:ℕ}(P:ParameterRationalPolynomial n)(m d:ℕ)
    (x:Ambient n)(hP:P.valid x):
    (rationalPolynomialZeroUpper P m d).holds x↔
      ∀i:ℕ,m ≤ i → i < d → (P.value x).coeff i=0:=by
  induction d with
  | zero=>simp [rationalPolynomialZeroUpper,SAExpr.holds]
  | succ k ih=>
    by_cases hm:m ≤ k
    · rw [rationalPolynomialZeroUpper,if_pos hm]
      simp only [SAExpr.holds,ParameterRational.zeroExpr_exact,ih,rationalPolynomialCoeff_value]
      constructor
      · rintro ⟨⟨_,hk⟩,h⟩ i hi hid
        by_cases he:i=k
        · simpa [he] using hk
        · exact h i hi (by omega)
      · intro h
        exact ⟨⟨rationalPolynomialCoeff_valid P k x hP,h k hm (by omega)⟩,
          fun i hi hk=>h i hi (by omega)⟩
    · rw [rationalPolynomialZeroUpper,if_neg hm]
      simp only [SAExpr.holds,true_iff]
      intro i hi hid
      omega

def rationalPolynomialDegreeExpr {n:ℕ}(P:ParameterRationalPolynomial n)(m:ℕ):SAExpr n:=
  .conj (rationalPolynomialValidExpr P)
    (.conj (.neg (rationalPolynomialCoeff P m).zeroExpr)
      (rationalPolynomialZeroUpper P (m+1) P.length))

theorem rationalPolynomialDegreeExpr_exact {n:ℕ}(P:ParameterRationalPolynomial n)(m:ℕ)
    (x:Ambient n):
    (rationalPolynomialDegreeExpr P m).holds x↔
      P.valid x∧(P.value x).degree=m:=by
  simp only [rationalPolynomialDegreeExpr,SAExpr.holds,rationalPolynomialValidExpr_exact,
    ParameterRational.zeroExpr_exact,rationalPolynomialCoeff_value]
  constructor
  · rintro ⟨hv,hn,hupper⟩
    have hne:(P.value x).coeff m≠0:=fun hz=>hn ⟨rationalPolynomialCoeff_valid P m x hv,hz⟩
    refine ⟨hv,le_antisymm ?_ (Polynomial.le_degree_of_ne_zero hne)⟩
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro i hi
    by_cases hil:i < P.length
    · exact (rationalPolynomialZeroUpper_exact P (m+1) P.length x hv).mp hupper i (by exact_mod_cast hi) hil
    · exact rationalPolynomial_coeff_zero_outside P x (by omega)
  · rintro ⟨hv,hd⟩
    have hne:(P.value x).coeff m≠0:=by
      have hp:P.value x≠0:=by intro h;rw [h,Polynomial.degree_zero] at hd; simp at hd
      have hm:(P.value x).natDegree=m:=by exact_mod_cast (Polynomial.degree_eq_natDegree hp).symm.trans hd
      rw [←hm,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp
    refine ⟨hv,fun h=>hne h.2,(rationalPolynomialZeroUpper_exact _ _ _ x hv).mpr ?_⟩
    intro i hi _
    exact (Polynomial.degree_le_iff_coeff_zero _ _).mp hd.le i (by exact_mod_cast (Nat.lt_of_succ_le hi))

def rationalPolynomialZeroExpr {n:ℕ}(P:ParameterRationalPolynomial n):SAExpr n:=
  .conj (rationalPolynomialValidExpr P) (rationalPolynomialZeroUpper P 0 P.length)

theorem rationalPolynomialZeroExpr_exact {n:ℕ}(P:ParameterRationalPolynomial n)(x:Ambient n):
    (rationalPolynomialZeroExpr P).holds x↔P.valid x∧P.value x=0:=by
  simp only [rationalPolynomialZeroExpr,SAExpr.holds,rationalPolynomialValidExpr_exact]
  constructor
  · rintro ⟨hv,hz⟩
    refine ⟨hv,?_⟩
    ext i
    rw [Polynomial.coeff_zero]
    by_cases hi:i < P.length
    · exact (rationalPolynomialZeroUpper_exact _ _ _ x hv).mp hz i (Nat.zero_le _) hi
    · exact rationalPolynomial_coeff_zero_outside P x (by omega)
  · rintro ⟨hv,hz⟩
    exact ⟨hv,(rationalPolynomialZeroUpper_exact _ _ _ x hv).mpr (by simp [hz])⟩

end
end R604
