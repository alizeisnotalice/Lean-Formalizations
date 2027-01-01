module

public import Gap.Angular.AngularIdentity
public import Gap.Selection.UniformPotentialBounds

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

open YauGap.Selection YauGap.Endpoint YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- One numerical bound for the centered Poisson potential of every smooth
charge under the actual probability stress, in all dimensions. -/
theorem charge_potential_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (ρ : Amb n → ℝ) (A : Amb n → End n)
      (h : SmoothPair ρ A) (u G : Amb n → ℝ) (hu : ContDiff ℝ ∞ u) (hG : ContDiff ℝ ∞ G),
      (∫ x, u x ∂round n) = 0 →
      (∀ x, ‖x‖ = Real.sqrt n → lapS u x = (∫ y,G y ∂weighted ρ) - ρ x*G x) →
        Real.sqrt (∫ x, ‖gradS u x‖^2 ∂round n) ≤ C * Real.sqrt (massSq (weighted ρ) G) := by
  obtain ⟨D,hD,hT⟩ := round_scalar_trace_corollary
  refine ⟨D * Real.sqrt 3,by positivity,?_⟩
  intro n hn ρ A h u G hu hG hm hEq
  have hn₀ : 0 < n := by omega
  let τ := weighted ρ
  have := h.2.2.1.1
  let U := ∫ x, ‖gradS u x‖^2 ∂round n
  let Y := massSq τ G
  let μ := ∫ x, G x ∂τ
  have hU : 0 ≤ U := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hQ : massSq (round n) u ≤ 2 * U := by
    have he := round_poincare_absolute hn hu
    simpa only [variance,hm,sub_zero,massSq,U] using he
  have hBound := (hT n hn τ A h.2.2.1 u hu 1 zero_lt_one le_rfl).2.1
  let p := stressHeatLp h.2.2.1 (Heat.actual_heat_kernel hn₀) hu 0
  have hp : p =ᵐ[τ] u := by
    have he := stressHeatLp_ae h.2.2.1 (Heat.actual_heat_kernel hn₀) hu (t := 0) le_rfl
    change p =ᵐ[τ] heatApply (Heat.kernel n) 0 u at he
    rwa [show heatApply (Heat.kernel n) 0 u = u from funext fun x ↦ by simp [heatApply]] at he
  have hM : ‖p‖^2 = massSq τ u := by
    simpa only [massSq,Real.norm_eq_abs,sq_abs] using lp_norm_sq_eq_of_ae _ u hp
  have hNorm : Real.sqrt (massSq τ u) ≤ D * Real.sqrt 3 * Real.sqrt U := by
    rw [← hM,Real.sqrt_sq (norm_nonneg _)]
    change ‖p‖ ≤ D * Real.sqrt 3 * Real.sqrt U
    change ‖p‖ ≤ D * Real.sqrt (massSq (round n) u + U) at hBound
    refine hBound.trans ?_
    rw [mul_assoc,← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hQ])) hD
  have hGreen : U = ∫ x, u x*G x ∂τ := by
    have hV := isotropic_round_stress hn₀
    have h₁ : Integrable (fun x ↦ μ*u x) (round n) := hV.integrable (hu.continuous.const_mul μ)
    have h₂ : Integrable (fun x ↦ ρ x*(u x*G x)) (round n) :=
      hV.integrable (h.1.continuous.mul (hu.continuous.mul hG.continuous))
    have hZ : (∫ x, u x * lapS u x ∂round n) = ∫ x, μ*u x - ρ x*(u x*G x) ∂round n := by
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      rw [hEq x hx]
      change u x*(μ-ρ x*G x) = _
      ring
    have he := round_green hn₀ hu hu
    simp only [real_inner_self_eq_norm_sq] at he
    unfold U
    rw [he,hZ,integral_sub h₁ h₂,integral_const_mul,hm,mul_zero,zero_sub,neg_neg,weighted_integral_eq_mul h]
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt
    (memLp_roundSupport h.2.2.1.2.1 hu.continuous)
    (memLp_roundSupport h.2.2.1.2.1 hG.continuous)
  have hCY : U ≤ Real.sqrt (massSq τ u) * Real.sqrt Y := by
    rw [hGreen]
    have hN := norm_integral_le_integral_norm (μ := τ) (fun x ↦ u x * G x)
    simp only [Real.norm_eq_abs,abs_mul] at hN
    exact (le_abs_self _).trans (hN.trans hCS)
  have hFull := hCY.trans (mul_le_mul_of_nonneg_right hNorm (Real.sqrt_nonneg Y))
  change Real.sqrt U ≤ _
  by_cases hZero : U = 0
  · rw [hZero,Real.sqrt_zero]
    positivity
  · have hPos := Real.sqrt_pos.mpr (lt_of_le_of_ne hU (Ne.symm hZero))
    apply le_of_mul_le_mul_right _ hPos
    calc
      Real.sqrt U * Real.sqrt U = U := Real.mul_self_sqrt hU
      _ ≤ D * Real.sqrt 3 * Real.sqrt U * Real.sqrt Y := hFull
      _ = _ := by ring

/-- The potential required by the angular identity exists for every smooth
charge. The scalar time primitive and its smooth representative agree on
the physical sphere. -/
theorem angular_charge_potential (hn : 0 < n) (h : SmoothPair ρ A) {G : Amb n → ℝ}
    (hG : ContDiff ℝ ∞ G) :
    ∃ u : Amb n → ℝ, ContDiff ℝ ∞ u ∧ (∫ x, u x ∂round n) = 0 ∧
      ∀ x, ‖x‖ = Real.sqrt n → lapS u x = (∫ y,G y ∂weighted ρ) - ρ x*G x := by
  let μ := ∫ y,G y ∂weighted ρ
  let f := fun x ↦ ρ x*G x
  have hf : ContDiff ℝ ∞ f := h.1.mul hG
  have := (isotropic_round_stress hn).1
  have hV := isotropic_round_stress hn
  have hMean : (∫ x, (f x-μ) ∂round n) = 0 := by
    rw [integral_sub (hV.integrable hf.continuous) (integrable_const μ),
      ← weighted_integral_eq_mul h G,integral_const]
    simp [μ]
  obtain ⟨u,hu,hm,he⟩ := smooth_poisson_centered hn (hf.sub contDiff_const) hMean
  exact ⟨u,hu,hm,fun x hx ↦ by
    change lapS u x = μ-f x
    have e := he x hx
    change -lapS u x = f x-μ at e
    linarith only [e]⟩

end YauGap.Geometry
