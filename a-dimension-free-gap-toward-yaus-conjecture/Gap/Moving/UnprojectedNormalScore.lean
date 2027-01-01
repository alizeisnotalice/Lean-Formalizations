module

public import Gap.Moving.WeakScoreContinuity
public import Gap.Moving.TangentialHeatScore

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace TensorProduct
open scoped ContDiff TensorProduct RealInnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Recovery YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

private theorem complement_quadratic_contraction (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (hA : Admissible x (A x)) (d : Amb n) :
    ‖complement A x d‖^2 ≤ ⟪complement A x d,d⟫_ℝ := by
  let B := complement A x
  have h := complement_pos hn hx hA (d-B d)
  change 0 ≤ ⟪B (d-B d), d-B d⟫ at h
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    complement_symmetric hA (B d) d,real_inner_self_eq_norm_sq] at h
  let e := B d
  have hQ : ⟪B e,e⟫ ≤ ‖e‖^2 := by
    change ⟪proj x e-A x e,e⟫ ≤ _
    rw [inner_sub_left,proj_apply,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hh : 0 ≤ (n:ℝ)⁻¹*(⟪x,e⟫ * ⟪x,e⟫) := mul_nonneg (by positivity) (mul_self_nonneg _)
    linarith only [hh,hA.2.2.1 e]
  change ⟪B (B d),B d⟫ ≤ ‖B d‖^2 at hQ
  linarith only [h,hQ]

/-- The full Killing normal-score term of an integrable nonnegative
source. The denominator is the true scalar heat kernel. -/
theorem weak_unprojected_normal_score (hn : 0 < n) (pair : SmoothPair ρ A)
    {l : ℝ} (hl : 0 < l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {W : Amb n → ℝ} (hW : Integrable W (weighted ρ)) (hW₀ : 0 ≤ᵐ[weighted ρ] W) :
    ‖normalScoreVector n (weighted ρ) A W l x‖^2 ≤
      stressHeatApply (weighted ρ) W l x*
        (∫ y, normalHeatScore A l x y*W y ∂weighted ρ) := by
  let τ := weighted ρ
  let k := kernel n l x
  let g := gradS k
  let B := complement A
  let V := fun y => W y • sphereBivector n y (B y (g y))
  let E := fun y => normalHeatScore A l x y*W y
  let F := fun y => k y*W y
  have hk := kernel_slice hn hl x
  have hG : Continuous g := (contDiff_gradS hk).continuous
  have hB : Continuous B := continuous_complement pair.2.1.continuous
  have hVf := sphereBivector_continuous (n := n) (f := id) continuous_id (hB.clm_apply hG)
  obtain ⟨D,hD⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hVf.continuousOn
  have hVi : Integrable V τ := hW.smul_bdd D hVf.aestronglyMeasurable hD
  have hEi : Integrable E τ := normalHeatScore_integrable_mul hn pair hl hx hW
  obtain ⟨D₁,hD₁⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hk.continuous.continuousOn
  have hFi : Integrable F τ := hW.bdd_mul hk.continuous.aestronglyMeasurable hD₁
  have hE₀ : 0 ≤ᵐ[τ] E := by
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1,hW₀] with y hy hAy hw
    exact mul_nonneg (div_nonneg (complement_pos hn hy hAy _) (kernel_positive hn hl hx hy).le) hw
  have hF₀ : 0 ≤ᵐ[τ] F := by
    filter_upwards [pair.2.2.1.2.1,hW₀] with y hy hw
    exact mul_nonneg (kernel_positive hn hl hx hy).le hw
  have hCS : ∀ᵐ y ∂τ, ‖V y‖^2 ≤ F y*E y := by
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hAy
    have hb0 : B y y = 0 := by
      change proj y y - A y y = 0
      rw [proj_apply_radial_zero hn hy,hAy.1,sub_zero]
    have hTang : ⟪B y (g y),y⟫ = 0 := by
      rw [complement_symmetric hAy,hb0,inner_zero_right]
    change ‖W y • sphereBivector n y (B y (g y))‖^2 ≤ F y*E y
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sphereBivector_norm_sq_tangent hn hy hTang]
    have hEq : F y*E y = (W y)^2*⟪B y (g y),g y⟫_ℝ := by
      change (k y*W y)*(⟪B y (g y),g y⟫_ℝ / k y * W y) = _
      have hk₀ : k y ≠ 0 := (kernel_positive hn hl hx hy).ne'
      field_simp [hk₀]
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (complement_quadratic_contraction hn hy hAy (g y)) (sq_nonneg _)
  change ‖-(∫ y, V y ∂τ)‖^2 ≤ (∫ y, F y ∂τ)*(∫ y, E y ∂τ)
  rw [norm_neg]
  exact integral_norm_sq_le_score_product hVi hFi hEi hF₀ hE₀ hCS

end YauGap.Moving
