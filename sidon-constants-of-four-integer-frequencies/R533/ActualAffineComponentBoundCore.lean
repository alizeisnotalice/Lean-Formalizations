module
public import R533.ActualAffineComponentCounting
@[expose] public section
noncomputable section
namespace R533
open Set MvPolynomial
open scoped BigOperators
variable {K ι ν : Type*} [Field K] [Infinite K] [Fintype ι] [DecidableEq ι]

/-- Assemble the weighted bound from the genuine maximal-isolated estimate in
each remaining-variable ring. The separate deformation theorem supplies the
one numerical input; this lemma does not assume a bound on all components. -/
theorem affine_weighted_component_core (f : ν → MvPolynomial ι K)
    (w d : ι → ℕ) (D : ℕ) (hf : ∀ i,weightedTotalDegree w (f i) ≤ D)
    (H : ∀ (s : Set ι) [Fintype (sᶜ : Set ι)]
      (g : (sᶜ : Set ι) → MvPolynomial (sᶜ : Set ι) (FractionRing (MvPolynomial s K))),
      (∀ i,weightedTotalDegree (fun j : (sᶜ : Set ι) => w j) (g i) ≤ D) →
      (affineIsolated (Ideal.span (Set.range g))).ncard ≤
        ∏ j : (sᶜ : Set ι), ((∑ k : (sᶜ : Set ι),w k*(d k-1))/w j + 1)) :
    (Ideal.span (Set.range f)).minimalPrimes.ncard ≤
      2^(Fintype.card ι) * ∏ j : ι,((∑ k : ι,w k*(d k-1))/w j+1) := by
  classical
  let cap := ∑ k : ι,w k*(d k-1)
  let B := ∏ j : ι,(cap / w j+1)
  have hBound (s : Set ι) :
      (affineIsolated ((Ideal.span (Set.range f)).map (affineCoordLocalize K s))).ncard ≤ B := by
    obtain ⟨g,hg,hsub⟩ := affine_local_square_degree f w D hf s
    have hcap : (∑ k : (sᶜ : Set ι),w k*(d k-1)) ≤ cap := by
      have hsplit := Fintype.sum_subtype_add_sum_subtype (fun i : ι => i ∈ sᶜ)
        (fun k => w k*(d k-1))
      change _ ≤ ∑ k : ι,w k*(d k-1)
      rw [← hsplit]
      exact Nat.le_add_right _ _
    calc
      _ ≤ (affineIsolated (Ideal.span (Set.range g))).ncard :=
        Set.ncard_le_ncard hsub (affineIsolated_finite _)
      _ ≤ ∏ j : (sᶜ : Set ι), ((∑ k : (sᶜ : Set ι),w k*(d k-1))/w j+1) := H s g hg
      _ ≤ ∏ j : (sᶜ : Set ι),(cap/w j+1) := by
        apply Finset.prod_le_prod'
        intro i _
        exact Nat.add_le_add_right (Nat.div_le_div_right hcap) _
      _ ≤ B := by
        have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun i : ι => i ∈ sᶜ) (fun k => cap/w k+1)
        change _ ≤ ∏ k : ι, (cap/w k+1)
        rw [← hsplit]
        apply Nat.le_mul_of_pos_right
        exact Finset.prod_pos (fun i _=>Nat.succ_pos _)
  calc
    _ ≤ ∑ s : Set ι,(affineIsolated
      ((Ideal.span (Set.range f)).map (affineCoordLocalize K s))).ncard :=
      affine_minimal_count_sum _
    _ ≤ ∑ _ : Set ι,B := Finset.sum_le_sum (fun s _=>hBound s)
    _ = _ := by simp [B,cap,Fintype.card_set]

end R533
