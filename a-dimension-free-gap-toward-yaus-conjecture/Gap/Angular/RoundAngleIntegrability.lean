module

public import Gap.Angular.RoundAngleComparison

open Metric MeasureTheory Filter
open scoped RealInnerProductSpace

@[expose] public section

namespace YauGap.RoundNormal

variable {Γ H ι : Type*} [Group Γ] [MeasurableSpace Γ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [Fintype ι]

local notation "S" => sphere (0 : H) 1

private theorem independentAverage_bounds_of (p q : ι → ℝ) (cost : ι → ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpMass : (∑ i, p i) = 1) (hqMass : (∑ i, q i) = 1)
    (M : ℝ) (hab : ∀ i j, 0 ≤ cost i j ∧ cost i j ≤ M) :
    0 ≤ independentAverage p q cost ∧ independentAverage p q cost ≤ M := by
  unfold independentAverage
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hp i) (hq j)) (hab i j).1, ?_⟩
  exact (weighted_label_row_le p q cost (fun _ ↦ M) hp hq hqMass
    (fun i j ↦ (hab i j).2)).trans_eq (by rw [← Finset.sum_mul, hpMass, one_mul])

theorem move_bounds (L : HalfTimeRotationLaw Γ H) (p : S → ι → ℝ) (ν : S → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (hp : ∀ x i, 0 ≤ p x i) (hpMass : ∀ x, (∑ i, p x i) = 1) (a : S × Γ) :
    0 ≤ move L p ν hν a ∧ move L p ν hν a ≤ 8 := by
  apply independentAverage_bounds_of _ _ _ (hp _) (hp _) (hpMass _) (hpMass _)
  intro i j
  let z := angleSample L ν hν a.1 a.2 i j
  refine ⟨z.movement_nonneg, (min_le_left _ _).trans ?_⟩
  have hx : ‖z.x - z.g z.x‖ ≤ 2 := by simpa [z.x_unit, one_add_one_eq_two] using norm_sub_le z.x (z.g z.x)
  have hu : ‖z.u - z.g z.u‖ ≤ 2 := by simpa [z.u_unit, one_add_one_eq_two] using norm_sub_le z.u (z.g z.u)
  unfold AngleSample.movementLeft
  nlinarith [norm_nonneg (z.x - z.g z.x), norm_nonneg (z.u - z.g z.u)]

theorem rotationAngle_bounds (L : HalfTimeRotationLaw Γ H) (p : S → ι → ℝ) (ν : S → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (hp : ∀ x i, 0 ≤ p x i) (hpMass : ∀ x, (∑ i, p x i) = 1) (a : S × Γ) :
    0 ≤ rotationAngle L p ν hν a ∧ rotationAngle L p ν hν a ≤ 1 := by
  apply independentAverage_bounds_of _ _ _ (hp _) (hp _) (hpMass _) (hpMass _)
  intro i j
  let z := angleSample L ν hν a.1 a.2 i j
  exact ⟨lineGap_nonneg (by simpa using z.u_unit) z.v_unit,
    sub_le_self _ (sq_nonneg _)⟩

theorem exteriorAngle_bounds (L : HalfTimeRotationLaw Γ H) (p : S → ι → ℝ) (ν : S → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (hp : ∀ x i, 0 ≤ p x i) (hpMass : ∀ x, (∑ i, p x i) = 1) (a : S × Γ) :
    0 ≤ exteriorAngle L p ν hν a ∧ exteriorAngle L p ν hν a ≤ 1 := by
  apply independentAverage_bounds_of _ _ _ (hp _) (hp _) (hpMass _) (hpMass _)
  intro i j
  let z := angleSample L ν hν a.1 a.2 i j
  exact ⟨lineGap_nonneg (norm_bivector_of_unit_orthogonal z.x_unit z.u_unit z.u_tangent)
    (norm_bivector_of_unit_orthogonal (by simpa using z.x_unit) z.v_unit z.v_tangent),
    sub_le_self _ (sq_nonneg _)⟩

theorem measurable_averaged_angle
    (L : HalfTimeRotationLaw Γ H) (p : S → ι → ℝ) (cost : ι → ι → S × Γ → ℝ)
    (hpm : ∀ i, Measurable (p · i)) (hcost : ∀ i j, Measurable (cost i j)) :
    Measurable (fun a : S × Γ ↦ independentAverage (p a.1) (p (L.roundRotation a.2 a.1))
      (fun i j ↦ cost i j a)) := by
  unfold independentAverage
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact ((hpm i).comp measurable_fst).mul
    ((hpm j).comp (roundRotation_measurable L)) |>.mul (hcost i j)

variable [SecondCountableTopology H]

theorem move_measurable (L : HalfTimeRotationLaw Γ H) (inv : Γ ≃ᵐ Γ)
    (hinv : ∀ g, L.rotation (inv g) = (L.rotation g).symm)
    (p : S → ι → ℝ) (ν : S → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (hpm : ∀ i, Measurable (p · i)) (hνm : ∀ i, Measurable (ν · i)) :
    Measurable (move L p ν hν) := by
  apply measurable_averaged_angle L p _ hpm
  intro i j
  have hx : Measurable (fun a : S × Γ ↦ a.1.val) := measurable_subtypeVal.comp measurable_fst
  have hy : Measurable (fun a : S × Γ ↦ L.rotation a.2 a.1.val) :=
    L.measurableAction.comp (measurable_snd.prodMk hx)
  have hu := (hνm i).comp (measurable_fst : Measurable (Prod.fst : S × Γ → S))
  have hv := (hνm j).comp (roundRotation_measurable L)
  have hgu : Measurable (fun a : S × Γ ↦ L.rotation a.2 (ν a.1 i)) :=
    L.measurableAction.comp (measurable_snd.prodMk hu)
  have hgv : Measurable (fun a : S × Γ ↦ (L.rotation a.2).symm (ν (L.roundRotation a.2 a.1) j)) := by
    simp_rw [← hinv]
    exact L.measurableAction.comp ((inv.measurable.comp measurable_snd).prodMk hv)
  exact (((hx.sub hy).norm.pow_const (2 : ℕ)).add ((hu.sub hgu).norm.pow_const (2 : ℕ))).min
    (((hy.sub hx).norm.pow_const (2 : ℕ)).add ((hv.sub hgv).norm.pow_const (2 : ℕ)))

theorem rotationAngle_measurable (L : HalfTimeRotationLaw Γ H) (p : S → ι → ℝ) (ν : S → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (hpm : ∀ i, Measurable (p · i)) (hνm : ∀ i, Measurable (ν · i)) :
    Measurable (rotationAngle L p ν hν) := by
  apply measurable_averaged_angle L p _ hpm
  intro i j
  have hu := (hνm i).comp (measurable_fst : Measurable (Prod.fst : S × Γ → S))
  have hv := (hνm j).comp (roundRotation_measurable L)
  have hgu : Measurable (fun a : S × Γ ↦ L.rotation a.2 (ν a.1 i)) :=
    L.measurableAction.comp (measurable_snd.prodMk hu)
  have hpair : Continuous (fun a : H × H ↦ ⟪a.1, a.2⟫) :=
    continuous_fst.inner continuous_snd
  exact measurable_const.sub ((hpair.measurable.comp (hgu.prodMk hv)).pow_const (2 : ℕ))

theorem exteriorAngle_measurable (L : HalfTimeRotationLaw Γ H) (p : S → ι → ℝ) (ν : S → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (hpm : ∀ i, Measurable (p · i)) (hνm : ∀ i, Measurable (ν · i)) :
    Measurable (exteriorAngle L p ν hν) := by
  apply measurable_averaged_angle L p _ hpm
  intro i j
  have hx : Measurable (fun a : S × Γ ↦ a.1.val) := measurable_subtypeVal.comp measurable_fst
  have hy : Measurable (fun a : S × Γ ↦ L.rotation a.2 a.1.val) :=
    L.measurableAction.comp (measurable_snd.prodMk hx)
  have hu := (hνm i).comp (measurable_fst : Measurable (Prod.fst : S × Γ → S))
  have hv := (hνm j).comp (roundRotation_measurable L)
  have hm (f g : S × Γ → H) (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun a ↦ ⟪f a, g a⟫) := by
    have hpair : Continuous (fun a : H × H ↦ ⟪a.1, a.2⟫) := continuous_fst.inner continuous_snd
    exact hpair.measurable.comp (hf.prodMk hg)
  simp only [angleSample, AngleSample.bivectorAngle, lineGap, inner_bivector_bivector]
  exact measurable_const.sub ((((hm _ _ hx hy).mul (hm _ _ hu hv)).sub
    ((hm _ _ hx hv).mul (hm _ _ hu hy))).pow_const (2 : ℕ))

end YauGap.RoundNormal
