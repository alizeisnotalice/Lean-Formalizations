module
public import Mathlib
@[expose] public section
noncomputable section
namespace R533
open Set MvPolynomial Finsupp
open scoped Pointwise
variable {R ι : Type*} [CommSemiring R]

theorem affine_weighted_monomial_le (w : ι → ℕ) (u : ι →₀ ℕ) (a : R) :
    weightedTotalDegree w (monomial u a) ≤ weight w u := by
  classical
  rw [weightedTotalDegree, Finset.sup_le_iff]
  intro m hm
  have he : m = u := Finset.mem_singleton.mp (support_monomial_subset hm)
  rw [he]

theorem affine_weighted_C_le (w : ι → ℕ) (a : R) :
    weightedTotalDegree w (C a) ≤ 0 := by
  change weightedTotalDegree w (monomial (0 : ι →₀ ℕ) a) ≤ 0
  simpa only [map_zero] using affine_weighted_monomial_le w (0 : ι →₀ ℕ) a

theorem affine_weighted_X_le (w : ι → ℕ) (i : ι) :
    weightedTotalDegree w (X i : MvPolynomial ι R) ≤ w i := by
  change weightedTotalDegree w (monomial (Finsupp.single i 1) (1:R)) ≤ w i
  simpa only [Finsupp.weight_single,one_smul] using affine_weighted_monomial_le w (Finsupp.single i 1) (1:R)

theorem affine_weighted_mul_le (w : ι → ℕ) (p q : MvPolynomial ι R) :
    weightedTotalDegree w (p*q) ≤ weightedTotalDegree w p + weightedTotalDegree w q := by
  classical
  rw [weightedTotalDegree, Finset.sup_le_iff]
  intro m hm
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
  rw [map_add]
  exact add_le_add (le_weightedTotalDegree w ha) (le_weightedTotalDegree w hb)

theorem affine_weighted_pow_le (w : ι → ℕ) (p : MvPolynomial ι R) (k : ℕ) :
    weightedTotalDegree w (p^k) ≤ k * weightedTotalDegree w p := by
  induction k with
  | zero => simpa using affine_weighted_C_le w (1:R)
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (affine_weighted_mul_le w _ _).trans (add_le_add ih le_rfl)

theorem affine_weighted_prod_le {ν : Type*} (w : ι → ℕ)
    (s : Finset ν) (p : ν → MvPolynomial ι R) (D : ν → ℕ)
    (h : ∀ i ∈ s,weightedTotalDegree w (p i) ≤ D i) :
    weightedTotalDegree w (∏ i ∈ s,p i) ≤ ∑ i ∈ s,D i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using affine_weighted_C_le w (1:R)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact (affine_weighted_mul_le w _ _).trans
      (add_le_add (h a (Finset.mem_insert_self _ _))
        (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))))

theorem affine_weighted_sum_le {ν : Type*} (w : ι → ℕ)
    (s : Finset ν) (p : ν → MvPolynomial ι R) (D : ℕ)
    (h : ∀ i ∈ s,weightedTotalDegree w (p i) ≤ D) :
    weightedTotalDegree w (∑ i ∈ s,p i) ≤ D := by
  classical
  rw [weightedTotalDegree, Finset.sup_le_iff]
  intro m hm
  by_contra! hd
  have hc : ∀ i ∈ s, (p i).coeff m = 0 := by
    intro i hi
    by_contra hc
    exact (not_le_of_gt hd)
      ((le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr hc)).trans (h i hi))
  have hzero : (∑ i ∈ s,p i).coeff m = 0 := by
    change (MvPolynomial.coeffAddMonoidHom m) (∑ i ∈ s,p i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero hc
  exact (MvPolynomial.mem_support_iff.mp hm) hzero

end R533
