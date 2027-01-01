module

public import Gap.Geometry.RoundCalculus
public import Gap.Geometry.ChargeExtension

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem ambient_gradient_chain {f : Amb n → ℝ} {φ : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hφ : Differentiable ℝ φ) (x : Amb n) :
    gradient (φ ∘ f) x = deriv φ (f x) • gradient f x := by
  unfold gradient
  rw [((hφ (f x)).hasDerivAt.comp_hasFDerivAt x (hf x).hasFDerivAt).fderiv, map_smul]

theorem ambient_gradient_mul {g f : Amb n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Amb n) :
    gradient (f*g) x = g x • gradient f x + f x • gradient g x := by
  unfold gradient
  rw [fderiv_mul (hf x) (hg x), map_add, map_smul, map_smul]
  exact add_comm _ _

theorem ambient_round_stress_grad {f : Amb n → ℝ}
    {x : Amb n} (hA : Admissible x (A x)) :
    ⟪A x (gradient f x), gradient f x⟫_ℝ = ⟪A x (gradS f x), gradS f x⟫_ℝ := by
  have h₁ : A x (gradS f x) = A x (gradient f x) :=
    DFunLike.congr_fun (comp_proj_of_annihilates hA.1) _
  have hz : ⟪A x (gradient f x), x⟫_ℝ = 0 := by rw [hA.2.1, hA.1, inner_zero_right]
  rw [h₁, gradS, proj_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    hz, mul_zero, mul_zero, sub_zero]

/-- A smooth scalar chain rule proved through the original stationary
Green pairing, in the form needed to take graph limits. -/
theorem smooth_weak_stress_chain (hn : 0 < n) (h : SmoothPair ρ A)
    {f g : Amb n → ℝ} {φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, φ (f x) * Lop A g x ∂weighted ρ) =
      (∫ x, deriv φ (f x) * Lop A f x * g x ∂weighted ρ) -
      ∫ x, deriv (deriv φ) (f x) * ⟪A x (gradS f x), gradS f x⟫_ℝ * g x ∂weighted ρ := by
  let d := deriv φ
  let E := fun x => ⟪A x (gradS f x), gradS f x⟫_ℝ
  have hd : ContDiff ℝ ∞ d := (show ContDiff ℝ (∞+1) φ by simpa using hφ).deriv'
  have hdd : ContDiff ℝ ∞ (deriv d) := (show ContDiff ℝ (∞+1) d by simpa using hd).deriv'
  have hφf : ContDiff ℝ ∞ (φ ∘ f) := hφ.comp hf
  have hdf : ContDiff ℝ ∞ (d ∘ f) := hd.comp hf
  have hdg : ContDiff ℝ ∞ ((d ∘ f)*g) := hdf.mul hg
  have hGreen₁ := mixedEnergy_eq_integral_Lop hn h hg hφf
  have hGreen₂ := mixedEnergy_eq_integral_Lop hn h hf hdg
  have hStress := h.2.2.1
  have hEL : Integrable (fun x => deriv d (f x) * E x * g x) (weighted ρ) :=
    hStress.integrable (((hdd.continuous.comp hf.continuous).mul
      ((h.2.1.continuous.clm_apply (contDiff_gradS hf).continuous).inner (contDiff_gradS hf).continuous)).mul
      hg.continuous)
  have hcomp : mixedEnergy (weighted ρ) A g (φ ∘ f) =
      mixedEnergy (weighted ρ) A f ((d ∘ f)*g) - ∫ x, deriv d (f x) * E x * g x ∂weighted ρ := by
    have hi : Integrable (fun x => ⟪A x (gradient f x), gradient ((d ∘ f)*g) x⟫_ℝ)
        (weighted ρ) := by
      have hgc {u : Amb n → ℝ} (hu : ContDiff ℝ ∞ u) : Continuous (gradient u) :=
        (toDual ℝ (Amb n)).symm.continuous.comp (hu.continuous_fderiv (by simp))
      exact hStress.integrable ((h.2.1.continuous.clm_apply (hgc hf)).inner (hgc hdg))
    unfold mixedEnergy
    rw [← integral_sub hi hEL]
    apply integral_congr_ae
    filter_upwards [hStress.2.2.2.1] with x hAx
    rw [ambient_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp)),
      ambient_gradient_mul (hdf.differentiable (by simp)) (hg.differentiable (by simp)),
      ambient_gradient_chain (hf.differentiable (by simp)) (hd.differentiable (by simp)),
      inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, hAx.2.1 (gradient g x) (gradient f x),
      real_inner_comm (gradient g x) (A x (gradient f x)), ambient_round_stress_grad hAx]
    change _ = _ - deriv d (f x) * E x * g x
    dsimp only [d,E,Function.comp_apply]
    ring
  rw [hGreen₁, hGreen₂] at hcomp
  have hswap : (∫ x, d (f x)*g x*Lop A f x ∂weighted ρ) =
      ∫ x, d (f x)*Lop A f x*g x ∂weighted ρ :=
    integral_congr_ae (ae_of_all _ fun x => mul_right_comm (d (f x)) (g x) (Lop A f x))
  simp only [Pi.mul_apply, Function.comp_apply] at hcomp
  rwa [hswap] at hcomp

end YauGap.Moving
