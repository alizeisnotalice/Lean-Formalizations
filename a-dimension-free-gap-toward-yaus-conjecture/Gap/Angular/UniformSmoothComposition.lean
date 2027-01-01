module

public import Gap.Angular.UniformVolumeHOne
public import Gap.Moving.WeakQuartic

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Selection YauGap.Moving

variable {n : ℕ}

private theorem smooth_scalar_lipschitz_of_deriv_bound {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {B : ℝ} (hB : ∀ r, |deriv f r| ≤ B) (r u : ℝ) :
    |f r-f u| ≤ B*|r-u| := by
  have hL := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun z (_ : z ∈ (univ : Set ℝ)) ↦ hf z)
    (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hB z) convex_univ (mem_univ u) (mem_univ r)
  simpa only [Real.norm_eq_abs] using hL

/-- The literal smooth scalar chain of a uniformly approximable spherical
first jet is again uniformly approximable. Its smooth approximants retain
the original global bound on the scalar profile. -/
theorem exists_uniform_round_jet_comp_approx {V : Amb n → ℝ} {D : Amb n → Amb n}
    (hApprox : ∀ δ > 0, ∃ u : Amb n → ℝ, ContDiff ℝ ∞ u ∧
      ∀ x, ‖x‖ = Real.sqrt n → |V x-u x| ≤ δ ∧ ‖D x-gradS u x‖ ≤ δ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hF : ∀ r, |f r| ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : Amb n → ℝ, ContDiff ℝ ∞ H ∧ (∀ x, |H x| ≤ 1) ∧
      ∀ x, ‖x‖ = Real.sqrt n →
        |H x-f (V x)| ≤ δ ∧ ‖gradS H x-deriv f (V x) • D x‖ ≤ δ := by
  have hDf : ContDiff ℝ ∞ (deriv f) :=
    (show ContDiff ℝ ((∞ : ℕ∞ω)+1) f by simpa using hf).deriv'
  have hDDf : ContDiff ℝ ∞ (deriv (deriv f)) :=
    (show ContDiff ℝ ((∞ : ℕ∞ω)+1) (deriv f) by simpa using hDf).deriv'
  obtain ⟨B,hB,hBD⟩ := YauGap.Moving.exists_abs_bound_of_compact_support hDf.continuous hfC.deriv
  obtain ⟨C,hC,hCD⟩ := YauGap.Moving.exists_abs_bound_of_compact_support hDDf.continuous hfC.deriv.deriv
  obtain ⟨u₀,hu₀,hU₀⟩ := hApprox 1 zero_lt_one
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  obtain ⟨L,hL⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    ((contDiff_gradS hu₀).continuous.continuousOn)
  let M := |L|+1
  let ε := δ/(1+B+C*M)
  have hM : 0 ≤ M := by unfold M; positivity
  have hDen : 0 < 1+B+C*M := by positivity
  have hε : 0 < ε := div_pos hδ hDen
  obtain ⟨u,hu,hU⟩ := hApprox ε hε
  let H := f ∘ u
  have hHF : ContDiff ℝ ∞ H := hf.comp hu
  refine ⟨H,hHF,(fun x ↦ hF (u x)),?_⟩
  intro x hx
  have hS : x ∈ S := by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx
  have hMx : ‖D x‖ ≤ M := by
    have h := norm_le_norm_sub_add (D x) (gradS u₀ x)
    exact h.trans ((add_le_add (hU₀ x hx).2 ((hL x hS).trans (le_abs_self L))).trans_eq (by unfold M; ring))
  have hVx := (hU x hx).1
  have hDx := (hU x hx).2
  have hL₁ := smooth_scalar_lipschitz_of_deriv_bound (hf.differentiable (by simp)) hBD (u x) (V x)
  have hL₂ := smooth_scalar_lipschitz_of_deriv_bound (hDf.differentiable (by simp)) hCD (u x) (V x)
  rw [abs_sub_comm] at hVx
  have hεeq : (1+B+C*M)*ε = δ := by unfold ε; field_simp
  have hBC := mul_nonneg (mul_nonneg hC hM) hε.le
  refine ⟨hL₁.trans ((mul_le_mul_of_nonneg_left hVx hB).trans (by nlinarith only [hεeq,hε.le,hBC])),?_⟩
  rw [show H = f ∘ u from rfl,round_gradient_chain (hu.differentiable (by simp)) (hf.differentiable (by simp))]
  have hAlg : deriv f (u x) • gradS u x-deriv f (V x) • D x =
      deriv f (u x) • (gradS u x-D x)+(deriv f (u x)-deriv f (V x)) • D x := by
    rw [smul_sub,sub_smul]
    abel
  rw [hAlg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,norm_sub_rev (gradS u x)]
  have hT₁ := mul_le_mul (hBD (u x)) hDx (norm_nonneg _) hB
  have hT₂ := mul_le_mul (hL₂.trans (mul_le_mul_of_nonneg_left hVx hC)) hMx
    (norm_nonneg _) (mul_nonneg hC hε.le)
  exact (add_le_add hT₁ hT₂).trans (by nlinarith only [hεeq,hε.le])

end YauGap.Geometry
