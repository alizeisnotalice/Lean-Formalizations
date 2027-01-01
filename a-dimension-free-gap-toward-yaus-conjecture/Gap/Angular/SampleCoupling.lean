module

public import Gap.Angular.AngularIntegrals
public import Gap.Angular.TensorCoordinates
public import Mathlib.MeasureTheory.Integral.Prod

open InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace TensorProduct

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Expected line projector in Hilbert tensor coordinates. -/
noncomputable def lineMoment (p : ι → ℝ) (ν : ι → H) : H ⊗[ℝ] H :=
  ∑ i, p i • lineTensor (ν i)

private theorem sum_pair_weights (p : ι → ℝ) (q : κ → ℝ)
    (hp : (∑ i, p i) = 1) (hq : (∑ j, q j) = 1) :
    ∑ i, ∑ j, p i * q j = 1 := by
  simp only [← Finset.mul_sum, hq, mul_one, hp]

/-- Independence of the two endpoint choices gives the tensor formula for
the angular integral. The two finite sums are independent even when the
endpoint locations coincide. -/
theorem lineMoment_angularAverage (p : ι → ℝ) (q : κ → ℝ) (ν : ι → H) (η : κ → H)
    (hp : (∑ i, p i) = 1) (hq : (∑ j, q j) = 1) :
    (∑ i, ∑ j, p i * q j * lineGap (ν i) (η j)) =
      1 - ⟪lineMoment p ν, lineMoment q η⟫ := by
  have inner_expand :
      ⟪lineMoment p ν, lineMoment q η⟫ =
        ∑ i, ∑ j, p i * q j * ⟪ν i, η j⟫ ^ 2 := by
    simp only [lineMoment, sum_inner, inner_sum, lineTensor]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    let X := ν i ⊗ₜ[ℝ] ν i
    let Y := η j ⊗ₜ[ℝ] η j
    calc
      _ = p i * ⟪X, q j • Y⟫ := real_inner_smul_left X (q j • Y) (p i)
      _ = (p i * q j) * ⟪X,Y⟫ := by
        have hright : ⟪X, q j • Y⟫ = q j * ⟪X,Y⟫ := real_inner_smul_right X Y (q j)
        rw [hright, mul_assoc]
      _ = _ := by
        change _ * inner ℝ (ν i ⊗ₜ[ℝ] ν i) (η j ⊗ₜ[ℝ] η j) = _
        rw [TensorProduct.inner_tmul]
        ring
  simp only [lineGap, mul_sub, mul_one, Finset.sum_sub_distrib,
    sum_pair_weights p q hp hq, inner_expand]

theorem tensorRotation_lineMoment (g : H ≃ₗᵢ[ℝ] H) (p : ι → ℝ) (ν : ι → H) :
    tensorRotation g (lineMoment p ν) = lineMoment p (g ∘ ν) := by
  simp [lineMoment, tensorRotation_lineTensor]

/-- The stored operator moment and the line moment are the same tensor. -/
theorem tensorCoordinates_of_lineMoment {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ H)
    (p : ι → ℝ) (ν : ι → H) (B : H →L[ℝ] H)
    (hB : B = ∑ i, p i • rankOne ℝ (ν i) (ν i)) :
    tensorCoordinates b B = lineMoment p ν := by
  have hsum (s : Finset ι) :
      tensorCoordinates b (∑ i ∈ s, p i • rankOne ℝ (ν i) (ν i)) =
        ∑ i ∈ s, p i • lineTensor (ν i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [tensorCoordinates]
    | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, tensorCoordinates_add,
          tensorCoordinates_smul, tensorCoordinates_rankOne, ih]
        rfl
  exact hB ▸ hsum Finset.univ

/-- Averaging an upper bound that is independent of the second endpoint label
requires only the stated probability normalization. -/
theorem weighted_label_row_le
    (p : ι → ℝ) (q : κ → ℝ) (cost : ι → κ → ℝ) (bound : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hqmass : (∑ j, q j) = 1)
    (hbound : ∀ i j, cost i j ≤ bound i) :
    (∑ i, ∑ j, p i * q j * cost i j) ≤ ∑ i, p i * bound i := by
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ j, p i * q j * bound i :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbound i j) (mul_nonneg (hp i) (hq j))
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hqmass, mul_one]

section Reversal

variable {Γ X : Type*} [MeasurableSpace Γ] [MeasurableSpace X]
variable {ω : Measure X} {rotationMeasure : Measure Γ} [SFinite ω] [SFinite rotationMeasure]

/-- The simultaneous endpoint swap and rotation reversal is symmetric under
the product of volume with an inversion-invariant rotation law. -/
theorem integral_rotation_reversal (R : Γ → X ≃ᵐ X) (inv : Γ ≃ᵐ Γ)
    (hR : ∀ g, MeasurePreserving (R g) ω ω) (hinv : MeasurePreserving inv rotationMeasure rotationMeasure)
    {F : X × Γ → ℝ} (hF : Integrable F (ω.prod rotationMeasure))
    (hRev : Integrable (fun p : X × Γ ↦ F (R p.2 p.1, inv p.2)) (ω.prod rotationMeasure)) :
    (∫ p, F (R p.2 p.1, inv p.2) ∂ω.prod rotationMeasure) = ∫ p, F p ∂ω.prod rotationMeasure := by
  rw [integral_prod_symm _ hRev, integral_prod_symm _ hF]
  calc
    _ = ∫ g, (∫ x, F (x, inv g) ∂ω) ∂rotationMeasure := by
      apply integral_congr_ae
      filter_upwards [] with g
      exact (hR g).integral_comp' (fun x ↦ F (x, inv g))
    _ = _ := hinv.integral_comp' (fun g ↦ ∫ x, F (x, g) ∂ω)

end Reversal

end YauGap
