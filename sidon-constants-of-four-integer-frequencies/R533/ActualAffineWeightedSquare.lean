module
public import R533.ActualAffineSquareReduction
@[expose] public section
noncomputable section
namespace R533
open Set MvPolynomial Finsupp

variable {K ι ν : Type*} [Field K] [Infinite K] [Fintype ι]

/-- The exact weight sublevel is a linear subspace, since each coefficient beyond
the threshold vanishes. -/
def affineWeightedSubspace (w : ι → ℕ) (D : ℕ) : Submodule K (MvPolynomial ι K) where
  carrier := {p | ∀ m : ι →₀ ℕ, D < weight w m → p.coeff m = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq m hm
    change (p+q).coeff m = 0
    rw [MvPolynomial.coeff_add, hp m hm, hq m hm, add_zero]
  smul_mem' := by
    intro a p hp m hm
    change (a • p).coeff m = 0
    rw [MvPolynomial.coeff_smul, hp m hm, smul_zero]

theorem affine_weighted_subspace_iff (w : ι → ℕ) (D : ℕ)
    (p : MvPolynomial ι K) :
    p ∈ affineWeightedSubspace (K:=K) w D ↔ weightedTotalDegree w p ≤ D := by
  classical
  constructor
  · intro hp
    rw [weightedTotalDegree, Finset.sup_le_iff]
    intro m hm
    by_contra! hc
    exact (MvPolynomial.mem_support_iff.mp hm) (hp m hc)
  · intro hp m hm
    by_contra hc
    exact (not_le_of_gt hm) ((le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr hc)).trans hp)

theorem affine_span_eq_linear_span (f : ν → MvPolynomial ι K) :
    Ideal.span (Set.range f) =
      Ideal.span (Submodule.span K (Set.range f) : Set (MvPolynomial ι K)) := by
  let I := Ideal.span (Set.range f)
  apply le_antisymm
  · exact Ideal.span_mono Submodule.subset_span
  · apply Ideal.span_le.2
    change (Submodule.span K (Set.range f) : Set (MvPolynomial ι K)) ⊆
      ((I : Submodule (MvPolynomial ι K) (MvPolynomial ι K)).restrictScalars K : Set (MvPolynomial ι K))
    exact Submodule.span_le.2 (fun _ hx => Ideal.subset_span hx)

/-- Genuine square linear equations preserve all original isolated prime
components and their weighted degrees. -/
theorem affine_weighted_square (f : ν → MvPolynomial ι K)
    (w : ι → ℕ) (D : ℕ) (hf : ∀ i, weightedTotalDegree w (f i) ≤ D) :
    ∃ g : ι → MvPolynomial ι K,
      (∀ i,g i ∈ Submodule.span K (Set.range f)) ∧
      (∀ i,weightedTotalDegree w (g i) ≤ D) ∧
      (∀ P ∈ (Ideal.span (Set.range f)).minimalPrimes,
        P.IsMaximal → P ∈ (Ideal.span (Set.range g)).minimalPrimes) := by
  classical
  let V := Submodule.span K (Set.range f)
  let I := Ideal.span (Set.range f)
  have hDim : ringKrullDim (MvPolynomial ι K) ≤
      (Fintype.card ι : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card]
    simp
  obtain ⟨g,hg⟩ := affine_square_reduction V I (affine_span_eq_linear_span f)
    (Fintype.card ι) hDim
  let eq := Fintype.equivFin ι
  let q : ι → MvPolynomial ι K := fun i => g (eq i)
  have hV : V ≤ affineWeightedSubspace (K:=K) w D := by
    apply Submodule.span_le.2
    rintro _ ⟨i,rfl⟩
    exact (affine_weighted_subspace_iff w D _).2 (hf i)
  refine ⟨q, fun i => (g (eq i)).property,
    fun i => (affine_weighted_subspace_iff w D _).1 (hV (g (eq i)).property),?_⟩
  intro P hP hMax
  have hR : Set.range q = Set.range (fun i => (g i : MvPolynomial ι K)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨eq i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨eq.symm i,by simp [q,eq]⟩
  rw [hR]
  exact (hg hP).resolve_right (fun h => h hMax)

end R533
