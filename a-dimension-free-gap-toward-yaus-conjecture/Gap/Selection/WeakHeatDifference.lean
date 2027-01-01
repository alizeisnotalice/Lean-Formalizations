module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology InnerProductSpace

namespace YauGap.Selection

variable {R H : Type*} [MeasurableSpace R]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
theorem norm_sub_sq_le_two (x y : H) : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  nlinarith only [h,sq_nonneg (‖x‖-‖y‖)]

/-- Subtract two genuine weak integrals with endpoint energy estimates.
The scalar integrability of the difference follows for every fixed probe. -/
theorem weak_heat_difference {τ : Measure R} {G : Submodule ℝ H}
    {F : R → Type*} [∀ r, NormedAddCommGroup (F r)] [∀ r, InnerProductSpace ℝ (F r)]
    (S : (r : R) → F r →ₗ[ℝ] G) (U V : (r : R) → F r)
    (J K : G) {E : ℝ}
    (hU : Integrable (fun r => ‖U r‖^2) τ) (hV : Integrable (fun r => ‖V r‖^2) τ)
    (hSub : AEStronglyMeasurable (fun r => ‖U r-V r‖^2) τ)
    (hE₁ : (∫ r,‖U r‖^2 ∂τ)+‖J‖^2 ≤ E) (hE₂ : (∫ r,‖V r‖^2 ∂τ)+‖K‖^2 ≤ E)
    (hJ : ∀ W : H, Integrable (fun r => ⟪(S r (U r)).val,W⟫_ℝ) τ ∧
      ⟪J.val,W⟫_ℝ = ∫ r,⟪(S r (U r)).val,W⟫_ℝ ∂τ)
    (hK : ∀ W : H, Integrable (fun r => ⟪(S r (V r)).val,W⟫_ℝ) τ ∧
      ⟪K.val,W⟫_ℝ = ∫ r,⟪(S r (V r)).val,W⟫_ℝ ∂τ) :
    Integrable (fun r => ‖U r-V r‖^2) τ ∧
      (∫ r,‖U r-V r‖^2 ∂τ)+‖J-K‖^2 ≤ 4*E ∧
      ∀ W : H, Integrable (fun r => ⟪(S r (U r-V r)).val,W⟫_ℝ) τ ∧
        ⟪(J-K).val,W⟫_ℝ = ∫ r,⟪(S r (U r-V r)).val,W⟫_ℝ ∂τ := by
  have hDom : Integrable (fun r => 2*(‖U r‖^2+‖V r‖^2)) τ := (hU.add hV).const_mul 2
  have hBound : ∀ᵐ r ∂τ, ‖U r-V r‖^2 ≤ 2*(‖U r‖^2+‖V r‖^2) :=
    ae_of_all _ fun r => norm_sub_sq_le_two (U r) (V r)
  have hI : Integrable (fun r => ‖U r-V r‖^2) τ :=
    hDom.mono' hSub (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hBound)
  have hIne := integral_mono_ae hI hDom hBound
  rw [integral_const_mul,integral_add hU hV] at hIne
  have hS := norm_sub_sq_le_two J K
  refine ⟨hI,by linarith only [hIne,hS,hE₁,hE₂],?_⟩
  intro W
  have hPair (r : R) : ⟪(S r (U r-V r)).val,W⟫_ℝ =
      ⟪(S r (U r)).val,W⟫_ℝ-⟪(S r (V r)).val,W⟫_ℝ := by
    rw [map_sub]
    exact inner_sub_left _ _ _
  simp_rw [hPair]
  exact ⟨(hJ W).1.sub (hK W).1,by
    rw [integral_sub (hJ W).1 (hK W).1,← (hJ W).2,← (hK W).2]
    exact inner_sub_left _ _ _⟩

end YauGap.Selection
