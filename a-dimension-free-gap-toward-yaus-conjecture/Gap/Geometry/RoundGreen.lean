module

public import Gap.Geometry.RoundStokes

/-! # Scalar Green identity on the radius-√n sphere -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem inner_proj_both (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (u v : Amb n) : ⟪proj x u, v⟫_ℝ = ⟪proj x u, proj x v⟫_ℝ := by
  have h := (proj_inner_swap x (proj x u) v)
  rw [proj_idempotent hn hx] at h
  exact h

theorem isotropic_Lop (hn : 0 < n) {f : Amb n → ℝ} {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    Lop isotropicStress f x = -(((n : ℝ) / ((n : ℝ) + 1)) * lapS f x) := by
  unfold Lop hessS
  rw [trace_covD_stress (isotropicStress_admissible hn hx), isotropic_stressDivTest hn hx]
  rfl

theorem round_green (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ x, ⟪gradS f x, gradS g x⟫_ℝ ∂round n) = -(∫ x, g x * lapS f x ∂round n) := by
  let a := (n : ℝ) / ((n : ℝ) + 1)
  have ha : 0 < a := div_pos (by exact_mod_cast hn) (by positivity)
  have hcon : Continuous (isotropicStress : Amb n → End n) := continuous_proj.const_smul a
  have h := mixedEnergy_eq_integral_Lop_of_continuous hn (isotropic_round_stress hn) hcon hf hg
  have hleft : mixedEnergy (round n) isotropicStress f g =
      a * ∫ x, ⟪gradS f x, gradS g x⟫_ℝ ∂round n := by
    rw [mixedEnergy, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change ⟪a • proj x (gradient f x), gradient g x⟫_ℝ =
      a * ⟪proj x (gradient f x), proj x (gradient g x)⟫_ℝ
    rw [real_inner_smul_left, inner_proj_both hn hx]
  have hright : (∫ x, g x * Lop isotropicStress f x ∂round n) =
      a * -(∫ x, g x * lapS f x ∂round n) := by
    rw [← integral_neg, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [isotropic_Lop hn hx]
    change _ * -(a * _) = _
    ring
  rw [hleft, hright] at h
  exact mul_left_cancel₀ ha.ne' h

theorem integral_round_lapS_zero (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) : (∫ x, lapS f x ∂round n) = 0 :=
  integral_divS_eq_zero hn (contDiff_gradS hf) (fun x hx => proj_tangent hn hx (gradient f x))

end YauGap.Geometry
