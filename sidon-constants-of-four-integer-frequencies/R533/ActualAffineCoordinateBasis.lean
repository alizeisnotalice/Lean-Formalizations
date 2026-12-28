module
public import Mathlib
@[expose] public section
noncomputable section
namespace R533
open Set MvPolynomial Algebra Function

variable {K ι A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]

/-- A transcendence basis can be chosen among the actual coordinate generators.
Repeated or algebraically dependent coordinate images are not artificially
declared independent. -/
theorem affine_coordinate_basis_of_adjoin (x : ι → A)
    (hx : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃ s : Set ι, IsTranscendenceBasis K (fun i : s => x i) := by
  classical
  have hA : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) A := by
    constructor
    intro z
    let D := Algebra.adjoin K (Set.range x)
    let u : D := ⟨z,by change z ∈ Algebra.adjoin K (Set.range x); rw [hx]; trivial⟩
    refine ⟨Polynomial.X - Polynomial.C u, ?_, ?_⟩
    · intro h
      have h' := congrArg (fun p : Polynomial D => p.coeff 1) h
      simp at h'
    · simp [u]
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_subset
    (R:=K) (A:=A) (Set.range x)
  have hh : ∀ z : t, ∃ i : ι, x i = z := fun z => ht z.property
  choose r hr using hh
  have hinj : Injective r := by
    intro z w he
    apply Subtype.ext
    rw [←hr z,←hr w,he]
  let e := Equiv.ofInjective r hinj
  refine ⟨Set.range r,?_⟩
  apply (isTranscendenceBasis_equiv' (R:=K) e (f:=fun i : Set.range r => x i)
    (g:=fun z : t => (z : A)) ?_).1 hb
  ext z
  exact hr z

variable (K) in
/-- Actual coordinate images generate the prime quotient polynomial ring. -/
theorem affine_quotient_coordinates_adjoin (P : Ideal (MvPolynomial ι K)) :
    Algebra.adjoin K
      (Set.range fun i : ι => Ideal.Quotient.mk P (X i)) = ⊤ := by
  have h : (MvPolynomial.aeval
    (fun i : ι => Ideal.Quotient.mk P (X i))).comp
      (AlgHom.id K (MvPolynomial ι K)) = Ideal.Quotient.mkₐ K P := by
    ext i
    simp [Ideal.Quotient.mkₐ_eq_mk]
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  have h' : MvPolynomial.aeval
    (R:=K) (fun i : ι => Ideal.Quotient.mk P (X i)) = Ideal.Quotient.mkₐ K P := by
    simpa using h
  rw [h']
  exact Ideal.Quotient.mkₐ_surjective K P

variable (K) in
/-- Actual quotient coordinate basis, also a basis in the genuine
fraction field of that quotient. -/
theorem affine_prime_coordinate_basis (P : Ideal (MvPolynomial ι K)) [P.IsPrime] :
    ∃ s : Set ι,
      IsTranscendenceBasis K (fun i : s => algebraMap (MvPolynomial ι K ⧸ P)
        (FractionRing (MvPolynomial ι K ⧸ P)) (Ideal.Quotient.mk P (X (i : ι)))) := by
  obtain ⟨s,hs⟩ := affine_coordinate_basis_of_adjoin
    (fun i : ι => Ideal.Quotient.mk P (X i)) (affine_quotient_coordinates_adjoin K P)
  have hAlg : Algebra.IsAlgebraic (MvPolynomial ι K ⧸ P)
      (FractionRing (MvPolynomial ι K ⧸ P)) := by infer_instance
  exact ⟨s, hs.algebraMap_comp⟩

end R533
