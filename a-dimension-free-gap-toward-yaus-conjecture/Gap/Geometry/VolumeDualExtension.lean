module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Representing a bounded smooth-test functional on the actual Hilbert jet space -/

@[expose] public noncomputable section

open InnerProductSpace
open scoped InnerProductSpace

namespace YauGap.Geometry

/-- The representing vector tests the underlying Hilbert space. This does
not require the image of the smooth jet map to be closed. -/
theorem exists_hilbert_test_of_linear_bound
    {D H : Type*} [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : D →ₗ[ℝ] H) (f : D →ₗ[ℝ] ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B*‖A x‖) :
    ∃ z : H, ‖z‖ ≤ B ∧ ∀ x, ⟪A x,z⟫_ℝ = f x := by
  have hKer : LinearMap.ker A ≤ LinearMap.ker f := by
    intro x hx
    have h₀ : A x = 0 := LinearMap.mem_ker.mp hx
    have hx := hf x
    rw [h₀,norm_zero,mul_zero] at hx
    exact LinearMap.mem_ker.mpr (abs_eq_zero.mp (le_antisymm hx (abs_nonneg _)))
  let p := LinearMap.range A
  let g₀ : p →ₗ[ℝ] ℝ := ((LinearMap.ker A).liftQ f hKer).comp A.quotKerEquivRange.symm.toLinearMap
  have hg₀ (x : D) : g₀ (A.rangeRestrict x) = f x := by
    change ((LinearMap.ker A).liftQ f hKer)
      (A.quotKerEquivRange.symm ⟨A x,LinearMap.mem_range_self A x⟩) = f x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hBound (y : p) : ‖g₀ y‖ ≤ B*‖y‖ := by
    obtain ⟨x,hx⟩ := y.property
    have he : y = A.rangeRestrict x := Subtype.ext hx.symm
    rw [he,hg₀]
    exact hf x
  let g : p →L[ℝ] ℝ := g₀.mkContinuous B hBound
  have hg : ‖g‖ ≤ B := LinearMap.mkContinuous_norm_le g₀ hB hBound
  obtain ⟨l,hl,hNorm⟩ := exists_extension_norm_eq p g
  let z := (InnerProductSpace.toDual ℝ H).symm l
  have hz : ‖z‖ = ‖l‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map l
  refine ⟨z,hz.trans_le (hNorm.trans_le hg),?_⟩
  intro x
  have he : ⟪z,A x⟫_ℝ = l (A x) := InnerProductSpace.toDual_symm_apply
  rw [real_inner_comm,he,← show ((A.rangeRestrict x : p) : H) = A x from rfl,hl]
  exact hg₀ x

end YauGap.Geometry
