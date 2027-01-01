module

public import Gap.Angular.TensorPowers
public import YauGap.Rotation.ExponentialGeometry

open InnerProductSpace NormedSpace
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable local instance : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)

/-- Exact unitary rotation under the skew generator of a coordinate plane. -/
noncomputable def coordinateRotation (u v : H) (t : ℝ) : unitary (H →L[ℝ] H) :=
  ⟨exp (t • planeKilling u v), exp_mem_unitary_of_mem_skewAdjoint (by
    apply skewAdjoint.mem_iff.mpr
    have hK : star (planeKilling u v) = -planeKilling u v := Rotation.star_planarGenerator u v
    rw [star_smul, hK, star_trivial, smul_neg])⟩

theorem coordinateRotation_add (u v : H) (s t : ℝ) :
    coordinateRotation u v (s+t) = coordinateRotation u v s * coordinateRotation u v t := by
  apply Subtype.ext
  change exp ((s+t) • planeKilling u v) = exp (s • planeKilling u v) * exp (t • planeKilling u v)
  rw [add_smul, exp_add_of_commute (((Commute.refl (planeKilling u v)).smul_left s).smul_right t)]

theorem coordinateRotation_zero (u v : H) : coordinateRotation u v 0 = 1 := by
  apply Subtype.ext
  change exp ((0 : ℝ) • planeKilling u v) = 1
  rw [zero_smul, exp_zero]

theorem coordinateRotation_neg (u v : H) (t : ℝ) :
    coordinateRotation u v (-t) = (coordinateRotation u v t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← coordinateRotation_add, neg_add_cancel, coordinateRotation_zero]

theorem differentiableAt_rotationRepresentationAlong
    (b : OrthonormalBasis ι ℝ H) (k : ℕ) (u v : H) (t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ rotationMomentRepresentation b k (coordinateRotation u v s)) t := by
  apply differentiableAt_pi.2
  intro i
  apply differentiableAt_pi.2
  intro j
  change DifferentiableAt ℝ (fun s ↦ ∏ a, rotationMatrixHom b (coordinateRotation u v s) (i a) (j a)) t
  let f (a : Fin k) (s : ℝ) := rotationMatrixHom b (coordinateRotation u v s) (i a) (j a)
  have hf (a : Fin k) : DifferentiableAt ℝ (f a) t := by
    simp only [f, rotationMatrixHom_apply, coordinateRotation]
    exact (((innerSL ℝ (b (i a))).hasFDerivAt).comp_hasDerivAt t
      (Rotation.hasDerivAt_skew_exp_apply (planeKilling u v) (b (j a)) t)).differentiableAt
  have hprod := DifferentiableAt.finsetProd (u := Finset.univ) (f := f) (fun a _ ↦ hf a)
  have he : (∏ a, f a) = fun s ↦ ∏ a, f a s := by
    ext s
    exact Finset.prod_apply _ _ _
  rwa [he] at hprod

section ExponentialFlow

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

/-- A differentiable one-parameter representation solves its generator ODE
after translating the derivative at time zero. -/
theorem hasDerivAt_of_mul_add {f : ℝ → E} {D : E} (h0 : HasDerivAt f D 0)
    (hm : ∀ s t, f (s+t) = f s * f t) (t : ℝ) :
    HasDerivAt f (D * f t) t := by
  have h₁ : HasDerivAt (fun s : ℝ ↦ f (s-t)) D t := by
    have h₀ : HasDerivAt f D (t-t) := by rw [sub_self]; exact h0
    have h₂ : HasDerivAt (fun s : ℝ ↦ s-t) 1 t := (hasDerivAt_id t).sub_const t
    have hh := h₀.scomp (h := fun s : ℝ ↦ s-t) t h₂
    rw [Function.comp_def, one_smul] at hh
    exact hh
  have he : (fun s : ℝ ↦ f (s-t) * f t) = f := by
    funext s
    rw [← hm, sub_add_cancel]
  have hh := h₁.mul_const (f t)
  change HasDerivAt (fun s ↦ f (s-t) * f t) _ t at hh
  rwa [he] at hh

theorem oneParameterRepresentation_exp
    {f : ℝ → E} {D : E} (hderiv : HasDerivAt f D 0) (hunit : f 0 = 1)
    (hm : ∀ s t, f (s+t) = f s * f t) (t : ℝ) :
    f t = exp (t • D) := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
  let g := fun s : ℝ ↦ exp (s • (-D)) * f s
  have hconst (s : ℝ) : HasDerivAt g 0 s := by
    have hd := (hasDerivAt_exp_smul_const (-D) s).mul (hasDerivAt_of_mul_add hderiv hm s)
    change HasDerivAt g _ s at hd
    convert hd using 1
    noncomm_ring
  have hg := is_const_of_deriv_eq_zero (fun s ↦ (hconst s).differentiableAt)
    (fun s ↦ (hconst s).deriv) t 0
  have hg' : exp (t • (-D)) * f t = 1 := by
    simpa only [g, zero_smul, exp_zero, hunit, one_mul] using hg
  calc
    f t = 1 * f t := (one_mul _).symm
    _ = (exp (t • D) * exp (t • (-D))) * f t := by
      rw [smul_neg, ← exp_add_of_commute (Commute.refl (t • D)).neg_right, add_neg_cancel, exp_zero]
    _ = exp (t • D) := by rw [mul_assoc, hg', mul_one]

end ExponentialFlow

/-- The generator in the order-`k` coordinate tensor representation. -/
noncomputable def coordinateMomentGenerator (b : OrthonormalBasis ι ℝ H) (k : ℕ)
    (u v : H) : Matrix (Fin k → ι) (Fin k → ι) ℝ :=
  deriv (fun s ↦ rotationMomentRepresentation b k (coordinateRotation u v s)) 0

theorem coordinateRotation_moment_exp (b : OrthonormalBasis ι ℝ H) (k : ℕ) (u v : H) (t : ℝ) :
    rotationMomentRepresentation b k (coordinateRotation u v t) =
      exp (t • coordinateMomentGenerator b k u v) := by
  apply oneParameterRepresentation_exp
    (differentiableAt_rotationRepresentationAlong b k u v 0).hasDerivAt
  · rw [coordinateRotation_zero, map_one]
  · intro s t
    rw [coordinateRotation_add, map_mul]

end YauGap
