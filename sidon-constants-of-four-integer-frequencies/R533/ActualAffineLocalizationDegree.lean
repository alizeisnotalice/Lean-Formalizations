module
public import R533.ActualAffineCoordinateLocalization
public import R533.ActualAffineWeightedArithmetic
@[expose] public section
noncomputable section
namespace R533
open Set MvPolynomial Finsupp
variable {K ι : Type*} [Field K]

/-- Moving coordinates to the coefficient field never increases the weighted
degree in the actual remaining coordinates. -/
theorem affine_coordinate_localize_degree (s : Set ι) (w : ι → ℕ)
    (p : MvPolynomial ι K) :
    weightedTotalDegree (fun i : (sᶜ : Set ι) => w i)
      (affineCoordLocalize K s p) ≤ weightedTotalDegree w p := by
  classical
  let L := FractionRing (MvPolynomial s K)
  let wr : (sᶜ : Set ι) → ℕ := fun i => w i
  let f := affineCoordLocalize K s
  have hx (i : ι) : weightedTotalDegree wr (f (X i)) ≤ w i := by
    by_cases hi : i ∈ s
    · let j : s := ⟨i,hi⟩
      change weightedTotalDegree wr (f (X (j : ι))) ≤ w i
      rw [show f (X (j : ι)) = C (algebraMap (MvPolynomial s K) L (X j)) from affineCoordLocalize_in s j]
      exact (affine_weighted_C_le wr _).trans (Nat.zero_le _)
    · let j : (sᶜ : Set ι) := ⟨i,hi⟩
      change weightedTotalDegree wr (f (X (j : ι))) ≤ w i
      rw [show f (X (j : ι)) = X j from affineCoordLocalize_out s j]
      exact affine_weighted_X_le wr j
  have hC (a : K) : weightedTotalDegree wr (f (C a)) ≤ 0 := by
    rw [show f (C a) = C (algebraMap (MvPolynomial s K) L (C a)) from affineCoordLocalize_C s a]
    exact affine_weighted_C_le wr _
  have hmono (m : ι →₀ ℕ) (c : K) :
      weightedTotalDegree wr (f (monomial m c)) ≤ weight w m := by
    rw [MvPolynomial.monomial_eq,map_mul,Finsupp.prod,map_prod]
    refine (affine_weighted_mul_le wr _ _).trans ?_
    calc
      weightedTotalDegree wr (f (C c)) +
          weightedTotalDegree wr (∏ i ∈ m.support,f (X i ^ m i))
          ≤ 0+∑ i∈m.support,m i*w i := by
        apply add_le_add (hC c)
        apply affine_weighted_prod_le wr
        intro i hi
        rw [map_pow]
        exact (affine_weighted_pow_le wr _ (m i)).trans (Nat.mul_le_mul_left _ (hx i))
      _ = weight w m := by simp [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul]
  change weightedTotalDegree wr (f p) ≤ weightedTotalDegree w p
  conv_lhs => rw [p.as_sum,map_sum]
  apply affine_weighted_sum_le wr
  intro m hm
  exact (hmono m _).trans (le_weightedTotalDegree w hm)

end R533
