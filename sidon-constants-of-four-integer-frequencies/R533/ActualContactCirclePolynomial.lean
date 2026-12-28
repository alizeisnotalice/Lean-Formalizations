module
public import R533.ActualContactFourExpression
public import R533.ActualLPExtremalAlign
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
namespace R533.Actual
open Polynomial Complex Finset Set Real
open scoped BigOperators ComplexConjugate
noncomputable section

def contactClearedExponent (H:ℕ)(n:Fin 4→ℤ)(i j:Fin 4):ℕ:=
  ((H:ℤ)+n i-n j).toNat

def contactClearedPolynomial (H:ℕ)(n:Fin 4→ℤ)(a:Fin 4→ℂ)(T:ℝ):ℂ[X]:=
  (∑i,∑j,C (a i*conj (a j))*X^(contactClearedExponent H n i j))-C (T:ℂ)*X^H

theorem contactClearedExponent_le {H:ℕ}{n:Fin 4→ℤ}(hn:∀i,0≤n i∧n i≤(H:ℤ))(i j:Fin 4):
    contactClearedExponent H n i j≤2*H:=by
  unfold contactClearedExponent
  have hi:=hn i
  have hj:=hn j
  omega

theorem contactClearedPolynomial_eval (H:ℕ)(n:Fin 4→ℤ)(a:Fin 4→ℂ)(T:ℝ)
    (hn:∀i,0≤n i∧n i≤(H:ℤ)) {z:ℂ}(hz:‖z‖=1):
    (contactClearedPolynomial H n a T).eval z=z^H*((‖evalLaurent n a z‖^2:ℝ)-T):=by
  have hz0:z≠0:=by intro h;simp[h] at hz
  have hC:conj z=z⁻¹:=by
    calc conj z=(z*conj z)*z⁻¹:=by field_simp
         _=z⁻¹:=by rw[Complex.mul_conj,Complex.normSq_eq_norm_sq,hz];norm_num
  unfold contactClearedPolynomial
  rw[Polynomial.eval_sub]
  simp only[eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,Complex.ofReal_sub]
  rw[←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  unfold evalLaurent
  simp only[map_sum,map_mul,map_zpow₀,hC,inv_zpow,Finset.sum_mul,Finset.mul_sum]
  rw[mul_sub]
  congr 1
  swap
  · ring
  simp only[Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hExp:((contactClearedExponent H n i j:ℕ):ℤ)=(H:ℤ)+n i-n j:=by
    unfold contactClearedExponent
    apply Int.toNat_of_nonneg
    have hi:=hn i;have hj:=hn j;omega
  rw[←zpow_natCast,hExp,sub_eq_add_neg,zpow_add₀ hz0,zpow_add₀ hz0,zpow_neg,zpow_natCast]
  ring

theorem contactClearedPolynomial_degree (H:ℕ)(n:Fin 4→ℤ)(a:Fin 4→ℂ)(T:ℝ)
    (hn:∀i,0≤n i∧n i≤(H:ℤ)):
    (contactClearedPolynomial H n a T).natDegree≤2*H:=by
  unfold contactClearedPolynomial
  refine (Polynomial.natDegree_sub_le_of_le (m:=2*H) (n:=2*H) ?_ ?_).trans (max_self _).le
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (contactClearedExponent_le hn i j)
  · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem contact_normalized_freq_bounds {A B H:ℕ}(hn:normalizedTuple A B H):
    ∀i,0≤fourTuple A B H i∧fourTuple A B H i≤(H:ℤ):=by
  rcases hn with ⟨hA,hAB,hBH,_,_⟩
  intro i
  fin_cases i <;> simp[fourTuple] <;> omega

theorem contactClearedPolynomial_top {A B H:ℕ}(hn:normalizedTuple A B H)(a:Fin 4→ℂ)(T:ℝ):
    (contactClearedPolynomial H (fourTuple A B H) a T).coeff (2*H)=a 3*conj (a 0):=by
  have hA:=hn.1
  have hAB:=hn.2.1
  have hBH:=hn.2.2.1
  unfold contactClearedPolynomial
  simp only[Polynomial.coeff_sub,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  have hH:H≠2*H:=by omega
  have hH':2*H≠H:=by omega
  have hExp(i j:Fin 4):2*H=contactClearedExponent H (fourTuple A B H) i j↔i=3∧j=0:=by
    fin_cases i <;> fin_cases j <;> simp[contactClearedExponent,fourTuple] <;> omega
  simp_rw[hExp]
  simp[hH,hH',Fin.sum_univ_four]

theorem contactClearedPolynomial_ne_zero {A B H:ℕ}(hn:normalizedTuple A B H)(a:Fin 4→ℂ)(T:ℝ)
    (ha0:a 0≠0)(ha3:a 3≠0):
    contactClearedPolynomial H (fourTuple A B H) a T≠0:=by
  intro h
  have hh:=contactClearedPolynomial_top hn a T
  rw[h,Polynomial.coeff_zero] at hh
  exact (mul_ne_zero ha3 ((_root_.map_ne_zero (starRingEnd ℂ)).2 ha0)) hh.symm

theorem actual_contact_active_finite {A B H:ℕ}(hn:normalizedTuple A B H)(a:Fin 4→ℂ)(T:ℝ)
    (ha0:a 0≠0)(ha3:a 3≠0):
    {z:ℂ|‖z‖=1∧‖evalLaurent (fourTuple A B H) a z‖^2=T}.Finite:=by
  let P:=contactClearedPolynomial H (fourTuple A B H) a T
  apply (Polynomial.finite_setOfPred_isRoot (contactClearedPolynomial_ne_zero hn a T ha0 ha3)).subset
  intro z hz
  change P.IsRoot z
  unfold P Polynomial.IsRoot
  rw[contactClearedPolynomial_eval H _ a T (contact_normalized_freq_bounds hn) hz.1,hz.2]
  simp

end
end R533.Actual
