module

public import Gap.Angular.BivectorGeometry
public import Mathlib.MeasureTheory.Function.L2Space

open Filter MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {α : Type*} [MeasurableSpace α]

/-- A rotation and two endpoint samples in the normalized radial coordinates.
The two tangent normals refer to their respective endpoints. -/
structure AngleSample (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  g : H ≃ₗᵢ[ℝ] H
  x : H
  u : H
  v : H
  x_unit : ‖x‖ = 1
  u_unit : ‖u‖ = 1
  v_unit : ‖v‖ = 1
  u_tangent : ⟪x, u⟫ = 0
  v_tangent : ⟪g x, v⟫ = 0

namespace AngleSample

noncomputable def rotationalAngle (z : AngleSample H) : ℝ :=
  lineGap (z.g z.u) z.v

noncomputable def bivectorAngle (z : AngleSample H) : ℝ :=
  lineGap (bivector z.x z.u) (bivector (z.g z.x) z.v)

noncomputable def movementLeft (z : AngleSample H) : ℝ :=
  ‖z.x - z.g z.x‖ ^ 2 + ‖z.u - z.g z.u‖ ^ 2

noncomputable def movementRight (z : AngleSample H) : ℝ :=
  ‖z.g z.x - z.x‖ ^ 2 + ‖z.v - z.g.symm z.v‖ ^ 2

noncomputable def movement (z : AngleSample H) : ℝ := min z.movementLeft z.movementRight

theorem movement_nonneg (z : AngleSample H) : 0 ≤ z.movement := by
  exact le_min (by unfold movementLeft; positivity) (by unfold movementRight; positivity)

theorem angle_le (z : AngleSample H) : z.bivectorAngle ≤ 2 * z.rotationalAngle + 8 * z.movement :=
  bivector_lineGap_rotation_le z.g z.x_unit z.u_unit z.v_unit z.u_tangent z.v_tangent

/-- The endpoint swap reverses the rotation. -/
noncomputable def reverse (z : AngleSample H) : AngleSample H where
  g := z.g.symm
  x := z.g z.x
  u := z.v
  v := z.u
  x_unit := by simpa using z.x_unit
  u_unit := z.v_unit
  v_unit := z.u_unit
  u_tangent := z.v_tangent
  v_tangent := by simpa using z.u_tangent

theorem movementLeft_reverse (z : AngleSample H) :
    z.reverse.movementLeft = z.movementRight := by
  simp [reverse, movementLeft, movementRight]

end AngleSample

/-- Rotation-transport angular integral against a measure of weighted endpoint samples.
`r` is the radius of the sphere, so the charges are evaluated on the sphere itself. -/
noncomputable def rotationalAngularIntegral (μ : Measure α) (z : α → AngleSample H)
    (r : ℝ) (F G : H → ℝ) : ℝ :=
  ∫ a, (F (r • (z a).x) * G (r • (z a).g (z a).x)) * (z a).rotationalAngle ∂μ

/-- Bivector angular integral, using the same two endpoint samples and weighting measure. -/
noncomputable def bivectorAngularIntegral (μ : Measure α) (z : α → AngleSample H)
    (r : ℝ) (F G : H → ℝ) : ℝ :=
  ∫ a, (F (r • (z a).x) * G (r • (z a).g (z a).x)) * (z a).bivectorAngle ∂μ

/-- Integral Cauchy–Schwarz for scalar functions with no sign assumption. -/
theorem integral_abs_mul_le_sqrt_mul_sqrt {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ a, |f a| * |g a| ∂μ) ≤
      Real.sqrt (∫ a, f a ^ 2 ∂μ) * Real.sqrt (∫ a, g a ^ 2 ∂μ) := by
  have hf' : MemLp (fun a ↦ |f a|) (ENNReal.ofReal (2 : ℝ)) μ := by simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using hf.norm
  have hg' : MemLp (fun a ↦ |g a|) (ENNReal.ofReal (2 : ℝ)) μ := by simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using hg.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun a ↦ abs_nonneg (f a)))
    (Eventually.of_forall (fun a ↦ abs_nonneg (g a))) hf' hg'
  norm_num [Real.rpow_two] at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  simpa only [sq_abs] using h

/-- The two-sided Schur step for Lemma 6.1. The endpoint moments are the two
density-weighted movement bounds; the bound is independent of the dimension
of the ambient Hilbert space and the law of the normal samples. -/
theorem angleComparison_of_movementBounds
    (μ : Measure α) (z : α → AngleSample H) (r : ℝ) (F G : H → ℝ) (M U V : ℝ)
    (hM : 0 ≤ M) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hF : ∀ᵐ a ∂μ, 0 ≤ F (r • (z a).x))
    (hG : ∀ᵐ a ∂μ, 0 ≤ G (r • (z a).g (z a).x))
    (h₁ : Integrable
      (fun a ↦ (F (r • (z a).x) * G (r • (z a).g (z a).x)) * (z a).bivectorAngle) μ)
    (h₂ : Integrable
      (fun a ↦ (F (r • (z a).x) * G (r • (z a).g (z a).x)) * (z a).rotationalAngle) μ)
    (hf : MemLp (fun a ↦ F (r • (z a).x) * Real.sqrt (z a).movement) 2 μ)
    (hg : MemLp (fun a ↦ G (r • (z a).g (z a).x) * Real.sqrt (z a).movement) 2 μ)
    (hleft : (∫ a, (F (r • (z a).x) * Real.sqrt (z a).movement)^2 ∂μ) ≤ M * U^2)
    (hright : (∫ a, (G (r • (z a).g (z a).x) * Real.sqrt (z a).movement)^2 ∂μ) ≤ M * V^2) :
    bivectorAngularIntegral μ z r F G ≤ 2 * rotationalAngularIntegral μ z r F G + 8 * M * U * V := by
  let f : α → ℝ := fun a ↦ F (r • (z a).x) * Real.sqrt (z a).movement
  let g : α → ℝ := fun a ↦ G (r • (z a).g (z a).x) * Real.sqrt (z a).movement
  have habs : Integrable (fun a ↦ |f a| * |g a|) μ := by
    have hf' : MemLp (fun a ↦ |f a|) 2 μ := by simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using hf.norm
    have hg' : MemLp (fun a ↦ |g a|) 2 μ := by simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using hg.norm
    exact (memLp_one_iff_integrable.mp (hf'.mul hg'))
  have integrand : ∀ᵐ a ∂μ, |f a| * |g a| =
      (F (r • (z a).x) * G (r • (z a).g (z a).x)) * (z a).movement := by
    filter_upwards [hF, hG] with a ha hb
    simp only [f, g, abs_of_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)),
      abs_of_nonneg (mul_nonneg hb (Real.sqrt_nonneg _))]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (z a).movement_nonneg]
  have hmove := habs.congr integrand
  have hcs := integral_abs_mul_le_sqrt_mul_sqrt hf hg
  have hrootU : Real.sqrt (M * U^2) = Real.sqrt M * U := by
    rw [Real.sqrt_mul hM, Real.sqrt_sq hU]
  have hrootV : Real.sqrt (M * V^2) = Real.sqrt M * V := by
    rw [Real.sqrt_mul hM, Real.sqrt_sq hV]
  have herror :
      (∫ a, (F (r • (z a).x) * G (r • (z a).g (z a).x)) * (z a).movement ∂μ) ≤ M * U * V := by
    rw [← integral_congr_ae integrand]
    calc
      _ ≤ Real.sqrt (∫ a, f a ^ 2 ∂μ) * Real.sqrt (∫ a, g a ^ 2 ∂μ) := hcs
      _ ≤ Real.sqrt (M * U^2) * Real.sqrt (M * V^2) := by
        gcongr
      _ = _ := by
        rw [hrootU, hrootV, mul_mul_mul_comm, Real.mul_self_sqrt hM]
        ring
  have hmono := integral_mono_ae h₁ ((h₂.const_mul 2).add (hmove.const_mul 8)) (by
    filter_upwards [hF, hG] with a ha hb
    have hh := mul_le_mul_of_nonneg_left (z a).angle_le (mul_nonneg ha hb)
    change _ ≤ 2 * (F (r • (z a).x) * G (r • (z a).g (z a).x) * (z a).rotationalAngle) +
      8 * (F (r • (z a).x) * G (r • (z a).g (z a).x) * (z a).movement)
    calc
      _ ≤ _ := hh
      _ = _ := by ring)
  change (∫ a, _ ∂μ) ≤ (∫ a,
    2 * (F (r • (z a).x) * G (r • (z a).g (z a).x) * (z a).rotationalAngle) +
    8 * (F (r • (z a).x) * G (r • (z a).g (z a).x) * (z a).movement) ∂μ) at hmono
  rw [integral_add (h₂.const_mul 2) (hmove.const_mul 8), integral_const_mul, integral_const_mul]
    at hmono
  unfold bivectorAngularIntegral rotationalAngularIntegral
  linarith only [hmono, herror]

end YauGap
