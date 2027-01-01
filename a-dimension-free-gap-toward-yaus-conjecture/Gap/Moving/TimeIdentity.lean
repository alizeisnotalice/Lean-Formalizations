module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic

/-! The time identity `eq:W:19` in Proposition 7.1. The coordinate `r` is
logarithmic time. -/

@[expose] public section

namespace YauGap.Moving

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The exact completion of the square for the time identity. -/
theorem moving_time_identity
    {v V h : ℝ → ℝ} {M : ℝ → H} {r s dv dh growth I : ℝ} {dM : H}
    (hs : s ≠ 0) (hv : v r ≠ 0) (hb : dv - growth / 2 * v r ≠ 0)
    (hv' : HasDerivAt v dv r) (hV' : HasDerivAt V (v r) r)
    (hh' : HasDerivAt h dh (V r / s)) (hM' : HasDerivAt M dM r) :
    let H₀ := h (V r / s)
    let b := dv - growth / 2 * v r
    H₀ * I + (dh / s) * ‖M r‖^2 =
      H₀ * (I - ‖dM‖^2 / b) + H₀ / b * ‖dM - (b / v r) • M r‖^2 +
      deriv (fun u => h (V u / s) * ‖M u‖^2 / v u) r +
      growth / 2 * H₀ * ‖M r‖^2 / v r := by
  dsimp only
  have hh₀ := hh'.comp r (hV'.div_const s)
  have hp : deriv (fun u => h (V u / s) * ‖M u‖^2 / v u) r =
      ((dh * (v r / s) * ‖M r‖^2 + h (V r / s) * (2 * ⟪M r, dM⟫_ℝ)) * v r -
        h (V r / s) * ‖M r‖^2 * dv) / (v r)^2 :=
    ((hh₀.mul hM'.norm_sq).div hv' hv).deriv
  rw [hp, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm (dM) (M r)]
  generalize heq : dv - growth / 2 * v r = b at hb ⊢
  have hdv : dv = b + growth / 2 * v r := by linarith only [heq]
  rw [hdv]
  field_simp [hs, hv, hb]
  <;> ring

end YauGap.Moving
