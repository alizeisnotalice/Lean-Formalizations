module
public import Gap.Core.Heat.StationaryMoments

/-! # Constant and linear moments, including their time evolution -/

@[expose] public noncomputable section
open MeasureTheory Finset
open scoped ContDiff InnerProductSpace
namespace YauGap.Heat
open YauGap.Geometry

variable {n : ℕ} {x : Amb n}

theorem evolve_eigen (hn : 0 < n) {F : ℕ → ℝ} (m : ℕ)
    (hf : ∀ j, jump n F j = -rate n m * F j) (N : ℕ) (t : ℝ) :
    evolve n N F t = wave n m t * F N := by
  conv_rhs => rw [← invert hn N F, mul_sum]
  apply sum_congr rfl
  intro l _
  by_cases hl : m = l
  · subst l
    ring
  · have he := transform_jump hn l F
    have he' : transform n l (jump n F) = -rate n m * transform n l F := by
      simp only [transform, hf, mul_sum]
      apply sum_congr rfl
      intros
      ring
    have hz : (rate n m - rate n l) * transform n l F = 0 := by
      linarith only [he,he']
    have hm := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ((rate_strict hn).injective.ne hl))
    simp [hm]

theorem evolve_one (hn : 0 < n) (N : ℕ) (t : ℝ) :
    evolve n N (fun _ => 1) t = 1 := by
  rw [evolve_eigen hn 0 (by intro j; simp [jump])]
  simp [wave]

theorem evolve_coef (hn : 0 < n) (m N : ℕ) (t : ℝ) :
    evolve n N (fun j => coef n j m) t = wave n m t * coef n N m := by
  apply evolve_eigen hn m
  intro j
  cases j with
  | zero =>
    cases m with
    | zero => simp
    | succ m => simp [coef_vanish n (Nat.zero_lt_succ m)]
  | succ j =>
    rw [jump_succ]
    linear_combination -coef_rate n j m

def tested (τ : Measure (Amb n)) (x : Amb n) (f : Amb n → ℝ) (j : ℕ) :=
  ∫ y, powerJet n 0 (coord x y) j * f y ∂τ

theorem tested_one (τ : Measure (Amb n)) (x : Amb n) : tested τ x (fun _ => 1) = moment τ x := by
  funext j
  simp only [tested, mul_one, moment]

theorem moment_times_coord (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (j : ℕ) :
    (∫ y, powerJet n 0 (coord x y) j * coord x y ∂round n) =
      scale n j / scale n (j+1) := by
  have he (r : ℝ) : powerJet n 0 r j * r =
      (scale n j / scale n (j+1)) * powerJet n 0 r (j+1) := by
    rw [powerJet_zero,powerJet_zero,power,power,pow_succ, ← mul_assoc (scale n j / _),
      div_mul_cancel₀ _ (scale_pos n (j+1)).ne',mul_assoc]
  simp only [he,integral_const_mul]
  rw [show (∫ y, powerJet n 0 (coord x y) (j+1) ∂round n) = 1 from round_moment hn hx _,mul_one]

theorem tested_coord (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) :
    tested (round n) x (fun y => 2 * coord x y - 1) = fun j => coef n j 1 := by
  funext j
  have hi := integrable_powerJet (isotropic_round_stress hn) x j
  have hc : Integrable (fun y => powerJet n 0 (coord x y) j * coord x y) (round n) := by
    simp only [powerJet_zero]
    exact (isotropic_round_stress hn).integrable
      (((power_smooth n j).continuous.comp (coord_smooth x).continuous).mul (coord_smooth x).continuous)
  have he (r : ℝ) : powerJet n 0 r j * (2*r-1) = 2*(powerJet n 0 r j*r) - powerJet n 0 r j := by ring
  simp only [tested,he]
  rw [integral_sub (hc.const_mul 2) hi,integral_const_mul,moment_times_coord hn hx,
    show (∫ y, powerJet n 0 (coord x y) j ∂round n) = 1 from round_moment hn hx _,
    scale_succ,coef_succ n j 0,coef_zero]
  have hs := scale_pos n j
  push_cast
  field_simp
  ring

end YauGap.Heat
