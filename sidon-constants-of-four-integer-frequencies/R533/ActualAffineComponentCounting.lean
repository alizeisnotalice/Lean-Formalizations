module
public import R533.ActualAffineLocalizationDegree
public import R533.ActualAffineWeightedSquare
@[expose] public section
noncomputable section
namespace R533
open Set MvPolynomial
variable {K ι ν : Type*} [Field K] [Infinite K] [Fintype ι]

/-- The maximal components of a closed algebraic set, without discarding its
positive dimensional components. -/
def affineIsolated {R : Type*} [CommRing R] (I : Ideal R) :=
    I.minimalPrimes ∩ {P | P.IsMaximal}

theorem affineIsolated_finite {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : (affineIsolated I).Finite :=
  I.finite_minimalPrimes_of_isNoetherianRing.subset Set.inter_subset_left

/-- Count all components via the 2^n actual coordinate choices. Contraction
can identify generic components but cannot create more original components. -/
theorem affine_minimal_count_sum (I : Ideal (MvPolynomial ι K)) :
    I.minimalPrimes.ncard ≤
      ∑ s : Set ι,(affineIsolated (I.map (affineCoordLocalize K s))).ncard := by
  classical
  let B (s : Set ι) : Set (Ideal (MvPolynomial ι K)) :=
    (Ideal.comap (affineCoordLocalize K s)) ''
      affineIsolated (I.map (affineCoordLocalize K s))
  have hb (s : Set ι) : (B s).Finite :=
    (affineIsolated_finite _).image _
  have hUnion : I.minimalPrimes ⊆ ⋃ s, B s := by
    intro P hP
    haveI : P.IsPrime := hP.isPrime
    obtain ⟨s,hs⟩ := affine_prime_coordinate_basis K P
    obtain ⟨Q,hQ,hmin,he⟩ := affine_coordinate_minimal_fiber I P hP s hs
    exact Set.mem_iUnion.mpr ⟨s,Q,⟨hmin,hQ⟩,he⟩
  calc
    I.minimalPrimes.ncard ≤ (⋃ s,B s).ncard :=
      Set.ncard_le_ncard hUnion (Set.finite_iUnion hb)
    _ ≤ ∑ s, (B s).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ _ := Finset.sum_le_sum (fun s _ => Set.ncard_image_le (affineIsolated_finite _))

/-- After moving a coordinate subset to the coefficient field, retain the exact
weighted degree and perform the true square-system reduction there. -/
theorem affine_local_square_degree
    (f : ν → MvPolynomial ι K) (w : ι → ℕ) (D : ℕ)
    (hf : ∀ i, weightedTotalDegree w (f i) ≤ D) (s : Set ι) :
    ∃ g : (sᶜ : Set ι) → MvPolynomial (sᶜ : Set ι) (FractionRing (MvPolynomial s K)),
      (∀ i,weightedTotalDegree (fun j : (sᶜ : Set ι) => w j) (g i) ≤ D) ∧
      affineIsolated ((Ideal.span (Set.range f)).map (affineCoordLocalize K s))
        ⊆ affineIsolated (Ideal.span (Set.range g)) := by
  classical
  let L := FractionRing (MvPolynomial s K)
  haveI : Infinite L := Infinite.of_injective (fun a : K =>
    algebraMap (MvPolynomial s K) L (C a))
    ((IsFractionRing.injective (MvPolynomial s K) L).comp (C_injective _ _))
  obtain ⟨g,_,hD,hG⟩ := affine_weighted_square
    (K:=L) (fun i=>affineCoordLocalize K s (f i))
    (fun j : (sᶜ : Set ι) => w j) D
    (fun i=>(affine_coordinate_localize_degree s w (f i)).trans (hf i))
  refine ⟨g,hD,?_⟩
  intro P hP
  refine ⟨?_,hP.2⟩
  apply hG _ _ hP.2
  have hMap : (Ideal.span (Set.range f)).map (affineCoordLocalize K s) =
      Ideal.span (Set.range fun i=>affineCoordLocalize K s (f i)) := by
    rw [Ideal.map_span,←Set.range_comp]
    rfl
  exact hMap ▸ hP.1

end R533
