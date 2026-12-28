module
public import R533.ActualAffineCoordinateBasis
@[expose] public section
noncomputable section
namespace R533
open Set MvPolynomial Algebra Function
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {K ι : Type*} [Field K]

/-- Exact polynomial ring isomorphism that treats the chosen coordinates as
coefficients, retaining all complementary coordinates as variables. -/
def affineCoordSplit (K : Type*) [Field K] (s : Set ι) :
    MvPolynomial ι K ≃+* MvPolynomial (sᶜ : Set ι) (MvPolynomial s K) := by
  classical
  let e : ι ≃ (sᶜ : Set ι) ⊕ s := (Equiv.Set.sumCompl s).symm.trans (Equiv.sumComm s (sᶜ : Set ι))
  exact (renameEquiv K e).toRingEquiv.trans
    (sumRingEquiv K (sᶜ : Set ι) s)

@[simp] theorem affineCoordSplit_C (s : Set ι) (a : K) :
    affineCoordSplit K s (C a) = C (C a) := by
  classical
  simp [affineCoordSplit]

@[simp] theorem affineCoordSplit_X_in (s : Set ι) (a : s) :
    affineCoordSplit K s (X (a : ι)) = C (X a) := by
  classical
  simp [affineCoordSplit, Equiv.Set.sumCompl_symm_apply]

@[simp] theorem affineCoordSplit_X_out (s : Set ι) (a : (sᶜ : Set ι)) :
    affineCoordSplit K s (X (a : ι)) = X a := by
  classical
  simp [affineCoordSplit, Equiv.Set.sumCompl_symm_apply_compl]

/-- The actual generic projection into polynomials over the rational function
field of the chosen coordinate subset. -/
def affineCoordLocalize (K : Type*) [Field K] (s : Set ι) :
    MvPolynomial ι K →+* MvPolynomial (sᶜ : Set ι) (FractionRing (MvPolynomial s K)) :=
  (algebraMap _ _).comp (affineCoordSplit K s).toRingHom

@[simp] theorem affineCoordLocalize_C (s : Set ι) (a : K) :
    affineCoordLocalize K s (C a) =
      C (algebraMap (MvPolynomial s K) (FractionRing (MvPolynomial s K)) (C a)) := by
  change MvPolynomial.map (algebraMap (MvPolynomial s K) (FractionRing (MvPolynomial s K))) (affineCoordSplit K s _) = _
  simp

@[simp] theorem affineCoordLocalize_in (s : Set ι) (a : s) :
    affineCoordLocalize K s (X (a : ι)) =
      C (algebraMap (MvPolynomial s K) (FractionRing (MvPolynomial s K)) (X a)) := by
  change MvPolynomial.map (algebraMap (MvPolynomial s K) (FractionRing (MvPolynomial s K))) (affineCoordSplit K s _) = _
  simp

@[simp] theorem affineCoordLocalize_out (s : Set ι) (a : (sᶜ : Set ι)) :
    affineCoordLocalize K s (X (a : ι)) = X a := by
  change MvPolynomial.map (algebraMap (MvPolynomial s K) (FractionRing (MvPolynomial s K))) (affineCoordSplit K s _) = _
  simp

/-- Any evaluation in an algebraic field extension has maximal kernel:
the actual image is an integral domain algebraic over its ground field. -/
theorem affine_algebraic_ker_maximal {L B E : Type*} [Field L] [CommRing B]
    [Algebra L B] [Field E] [Algebra L E] [Algebra.IsAlgebraic L E]
    (g : B →ₐ[L] E) : (RingHom.ker g.toRingHom).IsMaximal := by
  have hA : Algebra.IsAlgebraic L g.range :=
    Algebra.IsAlgebraic.of_injective g.range.val Subtype.val_injective
  have hI : Algebra.IsIntegral L g.range := Algebra.isAlgebraic_iff_isIntegral.mp hA
  letI : Field g.range :=
    (isField_of_isIntegral_of_isField' (R:=L) (S:=g.range) (Field.toIsField L)).toField
  have hM := RingHom.ker_isMaximal_of_surjective g.rangeRestrict.toRingHom
    g.rangeRestrict_surjective
  have hE : RingHom.ker g.rangeRestrict.toRingHom = RingHom.ker g.toRingHom := by
    ext a
    change (g.rangeRestrict a = 0) ↔ g a = 0
    exact Subtype.ext_iff
  exact hE ▸ hM

/-- Exact generic fiber at a transcendence-coordinate basis contracts to the
original prime and is a maximal ideal in the remaining polynomial ring. -/
theorem affine_coordinate_maximal_fiber (P : Ideal (MvPolynomial ι K)) [P.IsPrime]
    (s : Set ι) (hs : IsTranscendenceBasis K (fun i : s =>
      algebraMap (MvPolynomial ι K ⧸ P) (FractionRing (MvPolynomial ι K ⧸ P))
       (Ideal.Quotient.mk P (X (i : ι))))) :
    ∃ Q : Ideal (MvPolynomial (sᶜ : Set ι) (FractionRing (MvPolynomial s K))),
      Q.IsMaximal ∧ Q.comap (affineCoordLocalize K s) = P := by
  classical
  let A := FractionRing (MvPolynomial ι K ⧸ P)
  let L := FractionRing (MvPolynomial s K)
  let ψ : MvPolynomial ι K →+* A :=
    (algebraMap (MvPolynomial ι K ⧸ P) A).comp (Ideal.Quotient.mk P)
  let x : s → A := fun i => ψ (X (i : ι))
  have hb : IsTranscendenceBasis K x := hs
  let E := IntermediateField.adjoin K (Set.range x)
  let e : L ≃ₐ[K] E := hb.1.aevalEquivField
  let a : L →+* A := (E.val.toRingHom).comp e.toRingHom
  letI : Algebra L E := e.toRingHom.toAlgebra
  letI : Algebra L A := a.toAlgebra
  have hTower : IsScalarTower L E A := IsScalarTower.of_algebraMap_eq fun z => rfl
  have hE : Algebra.IsAlgebraic L E := by
    constructor
    intro v
    obtain ⟨u,rfl⟩ := e.surjective v
    exact isAlgebraic_algebraMap (R:=L) (A:=E) u
  have hA : Algebra.IsAlgebraic E A := hb.isAlgebraic_field
  have hLA : Algebra.IsAlgebraic L A := Algebra.IsAlgebraic.trans L E A
  let g : MvPolynomial (sᶜ : Set ι) L →ₐ[L] A :=
    aeval (fun i => ψ (X (i : ι)))
  let Q := RingHom.ker g.toRingHom
  refine ⟨Q, affine_algebraic_ker_maximal g, ?_⟩
  have heval (p : MvPolynomial s K) :
      a (algebraMap (MvPolynomial s K) L p) = aeval x p := by
    exact hb.1.aevalEquivField_algebraMap_apply_coe p
  have hh : g.toRingHom.comp (affineCoordLocalize K s) = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change g (affineCoordLocalize K s (C c)) = ψ (C c)
      rw [affineCoordLocalize_C]
      simp only [g,aeval_C]
      change a (algebraMap (MvPolynomial s K) L (C c)) = ψ (C c)
      rw [heval,aeval_C]
      rfl
    · intro i
      by_cases hi : i ∈ s
      · let j : s := ⟨i,hi⟩
        change g (affineCoordLocalize K s (X (j : ι))) = ψ (X i)
        rw [affineCoordLocalize_in,aeval_C]
        change a (algebraMap (MvPolynomial s K) L (X j)) = ψ (X i)
        rw [heval,aeval_X]
      · let j : (sᶜ : Set ι) := ⟨i,hi⟩
        change g (affineCoordLocalize K s (X (j : ι))) = ψ (X i)
        rw [affineCoordLocalize_out, aeval_X]
  ext p
  change ((g.toRingHom.comp (affineCoordLocalize K s)) p = 0) ↔ p ∈ P
  rw [hh]
  change algebraMap (MvPolynomial ι K ⧸ P) A (Ideal.Quotient.mk P p) = 0 ↔ p ∈ P
  rw [map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial ι K ⧸ P) A),
    Ideal.Quotient.eq_zero_iff_mem]

/-- Exact preservation of minimal primes after generic coordinate projection. -/
theorem affine_coordinate_minimal_fiber
    (I P : Ideal (MvPolynomial ι K)) (hP : P ∈ I.minimalPrimes)
    (s : Set ι) (hs : IsTranscendenceBasis K (fun i : s =>
      algebraMap (MvPolynomial ι K ⧸ P) (FractionRing (MvPolynomial ι K ⧸ P))
       (Ideal.Quotient.mk P (X (i : ι))))) :
    ∃ Q : Ideal (MvPolynomial (sᶜ : Set ι) (FractionRing (MvPolynomial s K))),
      Q.IsMaximal ∧ Q ∈ (I.map (affineCoordLocalize K s)).minimalPrimes ∧
      Q.comap (affineCoordLocalize K s) = P := by
  classical
  haveI : P.IsPrime := hP.isPrime
  obtain ⟨Q,hQ,he⟩ := affine_coordinate_maximal_fiber P s hs
  refine ⟨Q,hQ,?_,he⟩
  let e := affineCoordSplit K s
  let R0 := MvPolynomial (sᶜ : Set ι) (MvPolynomial s K)
  let R1 := MvPolynomial (sᶜ : Set ι) (FractionRing (MvPolynomial s K))
  let M := (nonZeroDivisors (MvPolynomial s K)).map (C (σ:=(sᶜ : Set ι)))
  have hL : IsLocalization M R1 := inferInstance
  have hmap : I.map (affineCoordLocalize K s) = (I.map e.toRingHom).map (algebraMap R0 R1) := by
    rw [Ideal.map_map]
    rfl
  rw [hmap,IsLocalization.minimalPrimes_map M R1]
  change Q.comap (algebraMap R0 R1) ∈ (I.map e.toRingHom).minimalPrimes
  have he' : (Q.comap (algebraMap R0 R1)).comap e.toRingHom = P := by
    rw [Ideal.comap_comap]
    exact he
  have he'' : Q.comap (algebraMap R0 R1) = P.map e.toRingHom := by
    rw [←he',Ideal.map_comap_of_surjective _ e.surjective]
  rw [he'',Ideal.minimalPrimes_map_of_surjective e.surjective]
  apply Set.mem_image_of_mem
  have hker : RingHom.ker e.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp e.injective
  simpa [hker] using hP

end R533
