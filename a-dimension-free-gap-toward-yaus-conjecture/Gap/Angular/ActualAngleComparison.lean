module

public import Gap.Angular.HeatAngleComparison
public import Gap.Angular.RotationScalarHeat
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.Topology.Algebra.Star.Unitary

open InnerProductSpace TensorProduct MeasureTheory Metric
open scoped RealInnerProductSpace TensorProduct

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def bivectorLinear (x : H) : H →ₗ[ℝ] H ⊗[ℝ] H :=
  (Real.sqrt 2)⁻¹ • ((TensorProduct.mk ℝ H H) x - (TensorProduct.mk ℝ H H).flip x)

theorem bivectorLinear_apply (x v : H) : bivectorLinear x v = bivector x v := rfl

/-- Fixed-space second moment of the bivector of a normal, obtained directly
from the ambient complementary tensor. -/
noncomputable def bivectorTensor {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (x : H) (B : H →L[ℝ] H) :
    (H ⊗[ℝ] H) ⊗[ℝ] (H ⊗[ℝ] H) :=
  TensorProduct.map (bivectorLinear x) (bivectorLinear x) (tensorCoordinates b B)

theorem bivectorTensor_of_normalLaw {d : ℕ} {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis (Fin d) ℝ H) (x : H) (B : H →L[ℝ] H)
    (p : κ → ℝ) (ν : κ → H)
    (hB : (∑ i, p i • rankOne ℝ (ν i) (ν i)) = B) :
    bivectorTensor b x B = lineMoment p (fun i ↦ bivector x (ν i)) := by
  rw [bivectorTensor, tensorCoordinates_of_lineMoment b p ν B hB.symm]
  simp only [lineMoment,lineTensor,map_sum,map_smul,TensorProduct.map_tmul,bivectorLinear_apply]

namespace RoundNormal

variable {n : ℕ}

local notation "S" => sphere (0 : Amb n) 1
local notation "ω" => Rotation.sphericalProbability (Amb n)

noncomputable def rotationBivectorAngle (n : ℕ) (hn : 0 < n)
    (A : Amb n → End n) (a : (sphere (0 : Amb n) 1) × RoundRotationGroup n) : ℝ :=
  let L := roundRotationHeatLaw n hn
  let x := a.1
  let y := L.roundRotation a.2 x
  1 - ⟪bivectorTensor (Heat.basis n) x.val (complement A (radial n x)),
    bivectorTensor (Heat.basis n) y.val (complement A (radial n y))⟫

noncomputable def rotationTangentAngle (n : ℕ) (hn : 0 < n)
    (A : Amb n → End n) (a : (sphere (0 : Amb n) 1) × RoundRotationGroup n) : ℝ :=
  let L := roundRotationHeatLaw n hn
  let x := a.1
  let y := L.roundRotation a.2 x
  1 - ⟪tensorRotation (L.rotation a.2) (tensorCoordinates (Heat.basis n) (complement A (radial n x))),
    tensorCoordinates (Heat.basis n) (complement A (radial n y))⟫

/-- Pair-kernel expression for the tangent rotation angular defect. -/
noncomputable def angularI (n : ℕ) (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (t : ℝ) (F G : sphere (0 : Amb n) 1 → ℝ) : ℝ :=
  let L := roundRotationHeatLaw n hn
  ∫ a, F a.1 * G (L.roundRotation a.2 a.1) * rotationTangentAngle n hn A a
    ∂pairMeasure L ρ (Real.sqrt n) t

/-- Pair-kernel expression for the angular defect in the fixed bivector
representation. The same scalar heat transition is used here. -/
noncomputable def angularIHat (n : ℕ) (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (t : ℝ) (F G : sphere (0 : Amb n) 1 → ℝ) : ℝ :=
  let L := roundRotationHeatLaw n hn
  ∫ a, F a.1 * G (L.roundRotation a.2 a.1) * rotationBivectorAngle n hn A a
    ∂pairMeasure L ρ (Real.sqrt n) t

/-- Rotation-to-bivector angle comparison on the actual stationary pair
with its scalar heat and rotation heat. The absolute constant 2880 is
uniform in the dimension and the time window. -/
theorem rotation_to_bivector_comparison (hn : 2 ≤ n) {t T κ : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (hκ : 0 ≤ κ)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hK : ∀ u, 0 < u → u ≤ T → ∀ y, ‖y‖ = Real.sqrt n →
      (∫ z, Heat.kernel n u y z * ρ z ∂round n) ≤ κ / Real.sqrt u)
    (F G : S → ℝ) (hmF : Measurable F) (hmG : Measurable G)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hFR : Integrable (fun x : S ↦ ρ (radial n x) * F x ^ 2) ω)
    (hGR : Integrable (fun x : S ↦ ρ (radial n x) * G x ^ 2) ω) :
    angularIHat n (by omega) ρ A t F G ≤ 2 * angularI n (by omega) ρ A t F G +
      2880 * κ * Real.sqrt t *
        Real.sqrt (∫ x : S, ρ (radial n x) * F x^2 ∂ω) *
        Real.sqrt (∫ x : S, ρ (radial n x) * G x^2 ∂ω) := by
  let hn0 : 0 < n := by omega
  let L := roundRotationHeatLaw n hn0
  have hIm : Measurable (Inv.inv : (RoundRotationGroup n) → RoundRotationGroup n) := by
    have hc : Continuous (fun g : RoundRotationGroup n ↦ ((g⁻¹ : RoundRotationGroup n) : End n)) :=
      (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
    exact (continuous_induced_rng.mpr hc).measurable
  let I : RoundRotationGroup n ≃ᵐ RoundRotationGroup n :=
    ⟨Equiv.inv _, hIm, hIm⟩
  have hI : MeasurePreserving I (L.law t) (L.law t) :=
    ⟨I.measurable, roundRotationHeatLaw_map_inv hn0 t⟩
  have hInv (g : RoundRotationGroup n) : L.rotation (I g) = (L.rotation g).symm := by
    change Unitary.linearIsometryEquiv g⁻¹ = (Unitary.linearIsometryEquiv g).symm
    rw [map_inv]
    rfl
  have hKL (u : ℝ) (hu : 0 < u) (huT : u ≤ T) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      (∫ g, ρ (L.rotation g y) ∂L.law u) ≤ κ / Real.sqrt u := by
    rw [Heat.roundRotationHeat_integral_scalar hn0 hu hy h.1.continuous.aestronglyMeasurable]
    exact hK u hu huT y hy
  obtain ⟨p,ν,hν,hpm,hp,hpmass,hB,hcmp⟩ := angular_comparison_smoothPair_of_rotation_heat
    L I ht hI hInv h hn hκ htT hKL
    (fun u hu _ _ hw ↦ by simpa only [neg_mul] using roundRotationHeat_coordinate_moment hn0 hu hw)
    F G hmF hmG hF0 hG0 hFR hGR
  have htangent (a : S × RoundRotationGroup n) :
      rotationAngle L p ν hν a = rotationTangentAngle n hn0 A a := by
    rcases a with ⟨x,g⟩
    exact rotationAngle_complement_pairing (Heat.basis n) L p ν hν hpmass
      (fun x ↦ complement A (radial n x)) hB x g
  have hbivector (a : S × RoundRotationGroup n) :
      exteriorAngle L p ν hν a = rotationBivectorAngle n hn0 A a := by
    rcases a with ⟨x,g⟩
    unfold rotationBivectorAngle
    dsimp only
    rw [bivectorTensor_of_normalLaw _ _ _ (p x) (ν x) (hB x),
      bivectorTensor_of_normalLaw _ _ _ (p (L.roundRotation g x)) (ν (L.roundRotation g x))
        (hB (L.roundRotation g x))]
    exact exteriorAngle_pairing L p ν hν hpmass x g
  simp_rw [htangent,hbivector] at hcmp
  exact hcmp

end RoundNormal
end YauGap
