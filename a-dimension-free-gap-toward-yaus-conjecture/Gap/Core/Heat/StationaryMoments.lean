module
public import Gap.Geometry.MixedBochner
public import Gap.Core.Heat.Generator
public import Gap.Geometry.CorrectedSquare

/-! # The sharp initial comparison needed for the stress heat density -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace YauGap.Heat
open YauGap.Geometry
variable {n : ℕ} {x y : Amb n} {A : Amb n → End n} {τ : Measure (Amb n)}

theorem power_smooth (n j : ℕ) : ContDiff ℝ ∞ (power n j) :=
  contDiff_const.mul (contDiff_id.pow j)

theorem powerJet_nonneg (n b j : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ powerJet n b r j :=
  mul_nonneg (mul_nonneg (scale_pos n j).le (Nat.cast_nonneg _)) (pow_nonneg hr _)

theorem powerJet_euler (n j : ℕ) (r : ℝ) :
    r * powerJet n 1 r j = j * powerJet n 0 r j := by
  cases j with
  | zero => simp [powerJet]
  | succ j =>
    simp only [powerJet,Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,
      Nat.succ_sub_one,pow_succ]
    push_cast
    ring

theorem stationary_initial_point (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n)
    (hy : ‖y‖ = Real.sqrt n) (hA : Admissible y (A y)) (j : ℕ) :
    -Lop A (power n j ∘ coord x) y ≤
      jump n (powerJet n 0 (coord x y)) j + ((j:ℝ)/n)/2 * powerJet n 0 (coord x y) j := by
  have hd (b : ℕ) : deriv (fun r => powerJet n b r j) = fun r => powerJet n (b+1) r j :=
    funext fun r => (powerJet_deriv n b j r).deriv
  have he : deriv (power n j) = fun r => powerJet n 1 r j := by
    simpa only [powerJet_zero] using hd 0
  rw [Lop_zonal hn x hy hA (power_smooth _ _),he,hd 1,← powerJet_equation]
  let r := coord x y
  have hr := coord_range hn hx hy
  have h1 := powerJet_nonneg n 1 j hr.1
  have h2 := powerJet_nonneg n 2 j hr.1
  have hq := mul_nonneg h2 (sub_nonneg.mpr (coord_stress_le hn hx hy hA))
  have hc := div_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) h1)
    (show (0:ℝ) ≤ 2*n by positivity)
  have hcoef : drift n r = (1/2-r) + (1/2-r)/n := by
    rw [drift]
    field_simp
  rw [hcoef]
  have hu := powerJet_euler n j (coord x y)
  unfold r
  linear_combination hq + hc + (1 / (2 * (n:ℝ))) * hu

def moment (τ : Measure (Amb n)) (x : Amb n) (j : ℕ) : ℝ :=
  ∫ y, powerJet n 0 (coord x y) j ∂τ

theorem moment_zero (τ : Measure (Amb n)) [IsProbabilityMeasure τ] (x : Amb n) :
    moment τ x 0 = 1 := by simp [moment]

theorem moment_nonneg (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n)
    (h : IsStress τ A) (j : ℕ) : 0 ≤ moment τ x j :=
  integral_nonneg_of_ae (h.2.1.mono fun _ hy => powerJet_nonneg n 0 j (coord_range hn hx hy).1)

theorem integrable_powerJet (h : IsStress τ A) (x : Amb n) (j : ℕ) :
    Integrable (fun y => powerJet n 0 (coord x y) j) τ := by
  simp only [powerJet_zero]
  exact h.integrable ((power_smooth n j).continuous.comp (coord_smooth x).continuous)

theorem integrable_Lop (h : IsStress τ A) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    Integrable (Lop A f) τ := by
  have := h.1
  have he : Continuous (fun p : Amb n × End n => -Smoothing.tr n (p.2.comp (hessS f p.1))) :=
    ((Smoothing.tr n).continuous.comp (continuous_snd.clm_comp
      ((contDiff_covD (contDiff_gradS hf)).continuous.comp continuous_fst))).neg
  exact (Smoothing.input_param h).integrable he

theorem moment_jump (h : IsStress τ A) (x : Amb n) (j : ℕ) :
    (∫ y, jump n (powerJet n 0 (coord x y)) j ∂τ) = jump n (moment τ x) j := by
  simp only [jump, moment, integral_const_mul,
    integral_sub (integrable_powerJet h x (j-1)) (integrable_powerJet h x j)]

theorem initial_comparison (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (h : IsStress τ A) (j : ℕ) :
    0 ≤ jump n (moment τ x) j + ((j:ℝ)/n)/2 * moment τ x j := by
  have hs := (power_smooth n j).comp (coord_smooth x)
  have hi : Integrable (fun y => jump n (powerJet n 0 (coord x y)) j) τ :=
    ((integrable_powerJet h x (j-1)).sub (integrable_powerJet h x j)).const_mul _
  have hm := integral_mono_ae (integrable_Lop h hs).neg
    (hi.add ((integrable_powerJet h x j).const_mul (((j:ℝ)/n)/2)))
    ((h.2.1.and h.2.2.2.1).mono fun _ hy => stationary_initial_point hn hx hy.1 hy.2 j)
  simp only [Pi.neg_apply, Pi.add_apply] at hm
  rw [integral_neg,integral_Lop_zero hn h hs,neg_zero,integral_add hi
    ((integrable_powerJet h x j).const_mul _),moment_jump h,integral_const_mul] at hm
  exact hm

theorem initial_bound (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (h : IsStress τ A) (j : ℕ) :
    moment τ x j ≤ 1 + (j:ℝ)/n := by
  have := h.1
  induction j with
  | zero => simp [moment_zero]
  | succ j ih =>
    have hp : 0 < rate n (j+1) - ((j+1:ℕ):ℝ)/n/2 := by
      have hl := bar_margin hn j (show (0:ℝ) ≤ 0 by norm_num)
      rw [bar_initial] at hl
      exact lt_of_lt_of_le (by positivity) hl
    apply le_of_mul_le_mul_left _ hp
    have he := initial_comparison hn hx h (j+1)
    rw [jump_succ] at he
    calc
      _ ≤ rate n (j+1) * moment τ x j := by linarith only [he]
      _ ≤ rate n (j+1) * (1 + (j:ℝ)/n) := mul_le_mul_of_nonneg_left ih (rate_nonneg _ _)
      _ ≤ _ := by
        rw [rate]
        push_cast
        field_simp
        nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) j]

theorem round_moment (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (j : ℕ) :
    moment (round n) x j = 1 := by
  induction j with
  | zero => exact moment_zero _ _
  | succ j ih =>
    have he := integral_round_lapS_zero hn ((power_smooth n (j+1)).comp (coord_smooth x))
    have hz : (fun y => lapS (power n (j+1) ∘ coord x) y) =ᵐ[round n]
        (fun y => jump n (powerJet n 0 (coord x y)) (j+1)) :=
      (round_support n).mono (fun _ hy => lap_power hn hx hy _)
    rw [integral_congr_ae hz,moment_jump (isotropic_round_stress hn),jump_succ,ih] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (rate_pos hn (Nat.succ_pos j)).ne')).symm

end YauGap.Heat
