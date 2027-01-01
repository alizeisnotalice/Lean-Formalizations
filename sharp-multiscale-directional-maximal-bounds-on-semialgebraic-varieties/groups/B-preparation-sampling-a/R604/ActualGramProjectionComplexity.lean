module
public import R604.ActualSylvesterGCDRank
public import R604.ActualParameterPolynomialSplit

@[expose] public section
namespace R604
open Polynomial
open scoped Matrix Classical
noncomputable section

theorem actual_mvMatrix_det_degree {a b :Type*} [Fintype b] [DecidableEq b]
    (M:Matrix b b (MvPolynomial a ℝ)) (D:ℕ)
    (h:∀ i j,(M i j).totalDegree≤D) :
    M.det.totalDegree≤Fintype.card b*D :=by
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  have hs : (((Equiv.Perm.sign e : ℤˣ):ℤ):MvPolynomial a ℝ).totalDegree=0 := by
    rw [←map_intCast (MvPolynomial.C : ℝ →+* MvPolynomial a ℝ)]
    exact MvPolynomial.totalDegree_C (σ:=a) (((Equiv.Perm.sign e : ℤˣ):ℤ):ℝ)
  rw [hs,zero_add]
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _≤∑ _ : b, D:=Finset.sum_le_sum (fun i _=>h (e i) i)
    _=Fintype.card b*D:=by simp

theorem actual_mvMatrix_charpoly_coeff_degree {a b :Type*}
    [Fintype b] [DecidableEq b] (M:Matrix b b (MvPolynomial a ℝ))
    (D k:ℕ) (h:∀ i j,(M i j).totalDegree≤D) :
    (M.charpoly.coeff k).totalDegree≤Fintype.card b*D:=by
  by_cases hK:k≤Fintype.card b
  · obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le hK
    have H : k = Fintype.card b-r := by omega
    rw [H,Matrix.charpoly_coeff_eq_sum_minors M r (by omega)]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have h0 : ((-1: MvPolynomial a ℝ)^r).totalDegree=0 :=by
      apply Nat.eq_zero_of_le_zero
      apply (MvPolynomial.totalDegree_pow _ _).trans
      simp [MvPolynomial.totalDegree_neg]
    rw [h0,zero_add]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro s hs
    apply (actual_mvMatrix_det_degree (M.submatrix (Subtype.val : s → b) (Subtype.val : s → b)) D (fun i j=>h i.val j.val)).trans
    rw [Fintype.card_coe,(Finset.mem_powersetCard.mp hs).2]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Matrix.charpoly_natDegree_eq_dim]; omega)]
    simp

theorem actual_mvMatrix_gram_entry_degree {a m n:Type*} [Fintype m]
    (S:Matrix m n (MvPolynomial a ℝ)) (D:ℕ)
    (h:∀ i j,(S i j).totalDegree≤D) :
    ∀i j,((Sᵀ*S) i j).totalDegree≤2*D:=by
  intro i j
  rw [Matrix.mul_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (h k i) (h k j)

theorem actual_sylvester_entry_degree {a:Type*}
    (P Q:Polynomial (MvPolynomial a ℝ)) (m n D:ℕ)
    (hP:∀k,(P.coeff k).totalDegree≤D)(hQ:∀k,(Q.coeff k).totalDegree≤D) :
    ∀i j, (sylvester P Q m n i j).totalDegree≤D:=by
  intro i j
  induction j using Fin.addCases <;> simp only [sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right] <;>
    split_ifs <;> simp_all

def actualGramProjectionCoefficient {a:Type*}
    (P Q:Polynomial (MvPolynomial a ℝ)) (m n k:ℕ) :MvPolynomial a ℝ :=
  let S:=sylvester P Q m n
  (Sᵀ*S).charpoly.coeff k

theorem actualGramProjectionCoefficient_degree {a:Type*}
    (P Q:Polynomial (MvPolynomial a ℝ)) (m n D k:ℕ)
    (hP:∀k,(P.coeff k).totalDegree≤D)(hQ:∀k,(Q.coeff k).totalDegree≤D) :
    (actualGramProjectionCoefficient P Q m n k).totalDegree≤(m+n)*(2*D):=by
  unfold actualGramProjectionCoefficient
  simpa only [Fintype.card_fin] using
    actual_mvMatrix_charpoly_coeff_degree _ (2*D) k
      (actual_mvMatrix_gram_entry_degree _ D (actual_sylvester_entry_degree P Q m n D hP hQ))

theorem actualGramProjectionCoefficient_specialize {n:ℕ}
    (P Q:ParameterPolynomial n) (m d k:ℕ)(x:Ambient n) :
    saEval (actualGramProjectionCoefficient P Q m d k) x =
      (let S:=sylvester (parameterPolynomialSpecialize P x)
         (parameterPolynomialSpecialize Q x) m d
       (Sᵀ*S).charpoly.coeff k):=by
  unfold saEval actualGramProjectionCoefficient parameterPolynomialSpecialize
  rw [gram_charpoly_specialize,sylvester_map_map]
  rfl

end
end R604
