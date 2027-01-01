module
public import R604.ActualRationalPolynomialCancellation

@[expose] public section
namespace R604
open Polynomial
noncomputable section

def rationalPolynomialRemainder {n:ℕ}(P Q:ParameterRationalPolynomial n)(m:ℕ):ℕ→ParameterRationalPolynomial n
  | 0=>P
  | k+1=>if m≤k then rationalPolynomialRemainder (rationalPolynomialCancel P Q k m) Q m k else P

/-- A full symbolic remainder, under a true divisor-degree branch.
The input parameter is otherwise arbitrary: field polynomial modulo
is exactly reproduced by the finite denominator-guarded operations,
including when intermediate leading coefficients happen to vanish. -/
theorem rationalPolynomialRemainder_correct {n:ℕ}(P Q:ParameterRationalPolynomial n)(m d:ℕ)
    (x:Ambient n)(hP:P.valid x)(hQ:Q.valid x)
    (hDp:(P.value x).degree<d)(hDq:(Q.value x).degree≤m)
    (hQm:(Q.value x).coeff m≠0):
    (rationalPolynomialRemainder P Q m d).valid x∧
      (rationalPolynomialRemainder P Q m d).value x=P.value x % Q.value x:=by
  have hQnz:Q.value x≠0:=by intro h; exact hQm (by simp [h])
  have hQdeg:(Q.value x).degree=m:=le_antisymm hDq (Polynomial.le_degree_of_ne_zero hQm)
  induction d generalizing P with
  | zero=>
    have h0:P.value x=0:=by
      rw [Polynomial.degree_lt_iff_coeff_zero] at hDp
      ext i
      exact hDp i (Nat.zero_le _)
    simp [rationalPolynomialRemainder,hP,h0]
  | succ k ih=>
    by_cases hmk:m≤k
    · rw [rationalPolynomialRemainder,if_pos hmk]
      have hPsmall:(P.value x).degree≤k:=by
        rw [Polynomial.degree_le_iff_coeff_zero]
        rw [Polynomial.degree_lt_iff_coeff_zero] at hDp
        intro i hi
        exact hDp i (by exact_mod_cast hi)
      obtain ⟨hv,he,hd⟩:=rationalPolynomialCancel_correct P Q k m x hP hQ hmk hPsmall hDq hQm
      obtain ⟨hr,hval⟩:=ih _ hv hd
      refine ⟨hr,hval.trans ?_⟩
      apply Polynomial.mod_eq_of_dvd_sub
      refine ⟨-(C ((P.value x).coeff k/(Q.value x).coeff m)*X^(k-m)),?_⟩
      rw [he]
      ring
    · rw [rationalPolynomialRemainder,if_neg hmk]
      refine ⟨hP,((Polynomial.mod_eq_self_iff hQnz).mpr ?_).symm⟩
      rw [hQdeg]
      exact hDp.trans_le (by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmk)))

end
end R604
