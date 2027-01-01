module
public import R604.ActualComplexPowerPolynomial

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadLiftBasePolynomial {n k:ℕ}(p:MvPolynomial (Fin n) ℝ):MvPolynomial (Fin (n+k)) ℝ:=
  MvPolynomial.rename (Fin.castAdd k) p

theorem cadLiftBasePolynomial_eval {n k:ℕ}(p:MvPolynomial (Fin n) ℝ)(y:Ambient n)(v:Fin k→ℝ):
    saEval (cadLiftBasePolynomial (k:=k) p) (cadTuplePoint y v)=saEval p y:=by
  unfold cadLiftBasePolynomial saEval
  rw [MvPolynomial.eval_rename]
  congr 2
  funext i
  exact cadTuplePoint_base y v i

theorem cadLiftBasePolynomial_degree {n k:ℕ}(p:MvPolynomial (Fin n) ℝ):
    (cadLiftBasePolynomial (k:=k) p).totalDegree≤p.totalDegree:=MvPolynomial.totalDegree_rename_le _ _

def cadComplexRootRePolynomial {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(D:ℕ):MvPolynomial (Fin (n+2)) ℝ:=
  ∑i:Fin (D+1),cadLiftBasePolynomial ((splitLastPolynomial p).coeff i.val)*(cadComplexPowerPair n i.val).1

def cadComplexRootImPolynomial {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(D:ℕ):MvPolynomial (Fin (n+2)) ℝ:=
  ∑i:Fin (D+1),cadLiftBasePolynomial ((splitLastPolynomial p).coeff i.val)*(cadComplexPowerPair n i.val).2

theorem cadComplexRootEval_sum {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D)(y:Ambient n)(z:ℂ):
    ((parameterPolynomialSpecialize (splitLastPolynomial p) y).map Complex.ofRealHom).eval z=
      ∑i:Fin (D+1),(saEval ((splitLastPolynomial p).coeff i.val) y:ℂ)*z^i.val:=by
  let q:Polynomial ℂ:=(parameterPolynomialSpecialize (splitLastPolynomial p) y).map Complex.ofRealHom
  have hd:q.natDegree≤D:=Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans ((splitLastPolynomial_natDegree p).trans hD))
  change q.eval z=_
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd),←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  unfold q parameterPolynomialSpecialize
  rw [Polynomial.coeff_map,Polynomial.coeff_map]
  rfl

theorem cadComplexRootRePolynomial_eval {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D)(y:Ambient n)(r s:ℝ):
    saEval (cadComplexRootRePolynomial p D) (cadTuplePoint y ![r,s])=
      (((parameterPolynomialSpecialize (splitLastPolynomial p) y).map Complex.ofRealHom).eval ⟨r,s⟩).re:=by
  rw [cadComplexRootEval_sum p hD]
  unfold cadComplexRootRePolynomial
  change MvPolynomial.eval _ _=_
  rw [map_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change saEval (cadLiftBasePolynomial _) _*saEval (cadComplexPowerPair n i.val).1 _=_
  rw [cadLiftBasePolynomial_eval,(cadComplexPowerPair_eval n i.val y r s).1]

theorem cadComplexRootImPolynomial_eval {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D)(y:Ambient n)(r s:ℝ):
    saEval (cadComplexRootImPolynomial p D) (cadTuplePoint y ![r,s])=
      (((parameterPolynomialSpecialize (splitLastPolynomial p) y).map Complex.ofRealHom).eval ⟨r,s⟩).im:=by
  rw [cadComplexRootEval_sum p hD]
  unfold cadComplexRootImPolynomial
  change MvPolynomial.eval _ _=_
  rw [map_sum,Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  change saEval (cadLiftBasePolynomial _) _*saEval (cadComplexPowerPair n i.val).2 _=_
  rw [cadLiftBasePolynomial_eval,(cadComplexPowerPair_eval n i.val y r s).2]

theorem cadComplexRootRePolynomial_degree {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D):
    (cadComplexRootRePolynomial p D).totalDegree≤D:=by
  unfold cadComplexRootRePolynomial
  apply mvTotalDegree_finset_sum_le
  intro i hi
  by_cases h:((splitLastPolynomial p).coeff i.val)=0
  · simp [h,cadLiftBasePolynomial]
  · exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add
      (cadLiftBasePolynomial_degree _) (cadComplexPowerPair_degree n i.val).1).trans
      ((splitLastPolynomial_coeff_degree p i.val h).trans hD))

theorem cadComplexRootImPolynomial_degree {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D):
    (cadComplexRootImPolynomial p D).totalDegree≤D:=by
  unfold cadComplexRootImPolynomial
  apply mvTotalDegree_finset_sum_le
  intro i hi
  by_cases h:((splitLastPolynomial p).coeff i.val)=0
  · simp [h,cadLiftBasePolynomial]
  · exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add
      (cadLiftBasePolynomial_degree _) (cadComplexPowerPair_degree n i.val).2).trans
      ((splitLastPolynomial_coeff_degree p i.val h).trans hD))

end
end R604
