module

public import Gap.Angular.RoundAngleIntegrability

open Metric MeasureTheory
open scoped RealInnerProductSpace TensorProduct

@[expose] public section

namespace YauGap.RoundNormal

variable {Γ H ι : Type*} [Group Γ] [MeasurableSpace Γ] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [Fintype ι]

local notation "S" => sphere (0 : H) 1

/-- The two-point kernel using rotated tangent tensor slots agrees exactly
with the angular average over normals. -/
theorem rotationAngle_pairing (L : HalfTimeRotationLaw Γ H) (p : S → ι → ℝ) (ν : S → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (hpMass : ∀ x, (∑ i, p x i) = 1) (x : S) (g : Γ) :
    rotationAngle L p ν hν (x,g) =
      1 - ⟪tensorRotation (L.rotation g) (lineMoment (p x) (ν x)),
        lineMoment (p (L.roundRotation g x)) (ν (L.roundRotation g x))⟫ := by
  rw [tensorRotation_lineMoment]
  exact lineMoment_angularAverage (p x) (p (L.roundRotation g x))
    (L.rotation g ∘ ν x) (ν (L.roundRotation g x)) (hpMass x) (hpMass (L.roundRotation g x))

/-- The bivector analogue uses the scalar heat action on the tensor coordinates:
both bivector-normal projections are in a single fixed ambient Hilbert space. -/
theorem exteriorAngle_pairing (L : HalfTimeRotationLaw Γ H) (p : S → ι → ℝ) (ν : S → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (hpMass : ∀ x, (∑ i, p x i) = 1) (x : S) (g : Γ) :
    exteriorAngle L p ν hν (x,g) =
      1 - ⟪lineMoment (p x) (fun i ↦ bivector x.val (ν x i)),
        lineMoment (p (L.roundRotation g x))
          (fun i ↦ bivector (L.roundRotation g x).val (ν (L.roundRotation g x) i))⟫ := by
  exact lineMoment_angularAverage (p x) (p (L.roundRotation g x))
    (fun i ↦ bivector x.val (ν x i))
    (fun i ↦ bivector (L.roundRotation g x).val (ν (L.roundRotation g x) i))
    (hpMass x) (hpMass (L.roundRotation g x))

theorem rotationAngle_complement_pairing {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ H)
    (L : HalfTimeRotationLaw Γ H) (p : S → ι → ℝ) (ν : S → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (hpMass : ∀ x, (∑ i, p x i) = 1)
    (B : S → H →L[ℝ] H)
    (hB : ∀ x, (∑ i, p x i • InnerProductSpace.rankOne ℝ (ν x i) (ν x i)) = B x)
    (x : S) (g : Γ) :
    rotationAngle L p ν hν (x,g) =
      1 - ⟪tensorRotation (L.rotation g) (tensorCoordinates b (B x)),
        tensorCoordinates b (B (L.roundRotation g x))⟫ := by
  rw [tensorCoordinates_of_lineMoment b (p x) (ν x) (B x) (hB x).symm,
    tensorCoordinates_of_lineMoment b _ _ _ (hB (L.roundRotation g x)).symm]
  exact rotationAngle_pairing L p ν hν hpMass x g

omit [MeasurableSpace H] [BorelSpace H] in
/-- Smoothed densities on a fixed-radius sphere have a globally bounded,
nonnegative extension with the same values on the sphere. The bound may
depend on the fixed input and disappears in the movement estimate. -/
theorem exists_bounded_density_extension [FiniteDimensional ℝ H]
    (ρ : H → ℝ) (hρ : Continuous ρ) (r : ℝ)
    (hρ0 : ∀ x, ‖x‖ = r → 0 ≤ ρ x) :
    ∃ (σ : H → ℝ) (M : ℝ), Continuous σ ∧
      (∀ x, 0 ≤ σ x ∧ σ x ≤ M) ∧ (∀ x, ‖x‖ = r → σ x = ρ x) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : H) r).bddAbove_image hρ.continuousOn
  refine ⟨fun x ↦ max 0 (min (ρ x) (max 0 C)), max 0 C,
    continuous_const.max (hρ.min continuous_const), ?_, ?_⟩
  · intro x
    exact ⟨le_max_left _ _, max_le (le_max_left _ _) (min_le_right _ _)⟩
  · intro x hx
    have hxs : x ∈ sphere (0 : H) r := by simpa only [mem_sphere_iff_norm, sub_zero]
    have hh : ρ x ≤ C := hC ⟨x, hxs, rfl⟩
    change max 0 (min (ρ x) (max 0 C)) = ρ x
    rw [min_eq_left (hh.trans (le_max_right _ _)), max_eq_right (hρ0 x hx)]

end YauGap.RoundNormal
