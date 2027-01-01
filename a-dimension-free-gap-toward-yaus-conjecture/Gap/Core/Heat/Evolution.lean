module
public import Gap.Core.Heat.Inverse
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Positive triangular finite evolution and its two generator identities -/

@[expose] public noncomputable section
open Finset
namespace YauGap.Heat
variable {n N : ℕ}

def jump (n : ℕ) (F : ℕ → ℝ) (j : ℕ) := rate n j * (F (j-1) - F j)

@[simp] theorem jump_zero (n : ℕ) (F : ℕ → ℝ) : jump n F 0 = 0 := by simp [jump]

theorem jump_succ (n : ℕ) (F : ℕ → ℝ) (j : ℕ) :
    jump n F (j+1) = rate n (j+1) * (F j - F (j+1)) := rfl

theorem transform_jump (hn : 0 < n) (l : ℕ) (F : ℕ → ℝ) :
    transform n l (jump n F) = -rate n l * transform n l F := by
  have hshift : (∑ j ∈ range (l+1), dual n l j * (rate n j * F (j-1))) =
      ∑ j ∈ range (l+1), dual n l (j+1) * (rate n (j+1) * F j) := by
    rw [sum_range_succ', sum_range_succ (fun j => dual n l (j+1) * (rate n (j+1) * F j)),
      dual_vanish n (show l < l+1 by omega)]
    simp
  simp only [transform, jump, mul_sub, sum_sub_distrib]
  rw [hshift, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  linear_combination -F j * (dual_rate hn l j)

def wave (n l : ℕ) (t : ℝ) := Real.exp (-rate n l * t)

theorem wave_deriv (n l : ℕ) (t : ℝ) :
    HasDerivAt (wave n l) (-rate n l * wave n l t) t := by
  rw [mul_comm]
  unfold wave
  simpa only [mul_one] using
    ((hasDerivAt_id' t).const_mul (-rate n l)).exp

def evolve (n N : ℕ) (F : ℕ → ℝ) (t : ℝ) :=
  ∑ l ∈ range (N+1), coef n N l * (wave n l t * transform n l F)

theorem evolve_initial (hn : 0 < n) (N : ℕ) (F : ℕ → ℝ) : evolve n N F 0 = F N := by
  simpa [evolve,wave] using invert hn N F

@[simp] theorem evolve_first (n : ℕ) (F : ℕ → ℝ) (t : ℝ) : evolve n 0 F t = F 0 := by
  simp [evolve,wave,transform,dual_diag]

theorem evolve_backward (hn : 0 < n) (N : ℕ) (F : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (evolve n N F) (evolve n N (jump n F) t) t := by
  unfold evolve
  apply HasDerivAt.fun_sum
  intro l _
  rw [transform_jump hn, show wave n l t * (-rate n l * transform n l F) =
      -rate n l * wave n l t * transform n l F by ring]
  exact ((wave_deriv n l t).mul_const _).const_mul _

theorem evolve_continuous (hn : 0 < n) (N : ℕ) (F : ℕ → ℝ) :
    Continuous (evolve n N F) :=
  continuous_iff_continuousAt.mpr fun t => (evolve_backward hn N F t).continuousAt

theorem evolve_step (hn : 0 < n) (N : ℕ) (F : ℕ → ℝ) (t : ℝ) :
    evolve n (N+1) (jump n F) t =
      rate n (N+1) * (evolve n N F t - evolve n (N+1) F t) := by
  have he : evolve n N F t =
      ∑ l ∈ range (N+1+1), coef n N l * (wave n l t * transform n l F) := by
    rw [sum_range_succ, coef_vanish n (show N < N+1 by omega), zero_mul, add_zero]
    rfl
  rw [he, evolve, evolve, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro l _
  rw [transform_jump hn]
  linear_combination wave n l t * transform n l F * (coef_rate n N l)

theorem evolve_forward (hn : 0 < n) (N : ℕ) (F : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (evolve n (N+1) F) (rate n (N+1) * (evolve n N F t - evolve n (N+1) F t)) t :=
  evolve_step hn N F t ▸ evolve_backward hn (N+1) F t

end YauGap.Heat
