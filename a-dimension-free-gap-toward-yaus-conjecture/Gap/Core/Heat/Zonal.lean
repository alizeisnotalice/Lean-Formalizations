module
public import Gap.Core.Heat.Evolution
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Polynomial modes for the shifted spherical coordinate -/

@[expose] public noncomputable section
open Finset
namespace YauGap.Heat
variable {n : ℕ}

def powerJet (n b : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  scale n j * ((j.descFactorial b : ℕ) : ℝ) * r ^ (j-b)

@[simp] theorem powerJet_zero (n : ℕ) (r : ℝ) (j : ℕ) :
    powerJet n 0 r j = power n j r := by simp [powerJet,power]

theorem powerJet_deriv (n b j : ℕ) (r : ℝ) :
    HasDerivAt (fun u => powerJet n b u j) (powerJet n (b+1) r j) r := by
  unfold powerJet
  rw [Nat.descFactorial_succ, Nat.sub_add_eq]
  push_cast
  convert (hasDerivAt_pow (j-b) r).const_mul (scale n j * (j.descFactorial b:ℝ)) using 1
  ring

def diffusion (n : ℕ) (r : ℝ) := r*(1-r)/n

def drift (n : ℕ) (r : ℝ) := ((n:ℝ)+1)*(1-2*r)/(2*n)

theorem powerJet_equation (n : ℕ) (r : ℝ) (j : ℕ) :
    diffusion n r * powerJet n 2 r j + drift n r * powerJet n 1 r j =
      jump n (powerJet n 0 r) j := by
  rcases j with _|(_|j)
  · simp [powerJet]
  · rw [jump_succ]
    simp only [powerJet, Nat.descFactorial_succ, Nat.descFactorial_zero, scale_succ,
      scale_zero, diffusion, drift, rate]
    norm_num
    by_cases hn : (n:ℝ) = 0
    · simp [hn]
    field_simp
  · rw [jump_succ]
    simp only [powerJet, Nat.descFactorial_succ, Nat.descFactorial_zero,
      Nat.sub_zero, Nat.succ_sub_succ_eq_sub, diffusion, drift, rate]
    rw [scale_succ n (j+1)]
    simp only [pow_succ]
    push_cast
    by_cases hn : (n:ℝ) = 0
    · simp [hn]
    field_simp
    ring

def zonal (n b l : ℕ) (r : ℝ) := transform n l (powerJet n b r)

theorem zonal_deriv (n b l : ℕ) (r : ℝ) :
    HasDerivAt (zonal n b l) (zonal n (b+1) l r) r := by
  unfold zonal transform
  exact HasDerivAt.fun_sum (fun j _ => (powerJet_deriv n b j r).const_mul _)

theorem zonal_equation (hn : 0 < n) (l : ℕ) (r : ℝ) :
    diffusion n r * zonal n 2 l r + drift n r * zonal n 1 l r =
      -rate n l * zonal n 0 l r := by
  unfold zonal
  rw [← transform_jump hn]
  simp only [transform, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← powerJet_equation]
  ring

/-- Differentiated heat series summand with a time and b spatial derivatives. -/
def term (n a b l : ℕ) (t r : ℝ) := (-rate n l) ^ a * wave n l t * zonal n b l r

theorem term_deriv_t (n a b l : ℕ) (t r : ℝ) :
    HasDerivAt (fun u => term n a b l u r) (term n (a+1) b l t r) t := by
  unfold term
  convert ((wave_deriv n l t).const_mul ((-rate n l)^a)).mul_const (zonal n b l r) using 1
  ring

theorem term_deriv_r (n a b l : ℕ) (t r : ℝ) :
    HasDerivAt (term n a b l t) (term n a (b+1) l t r) r :=
  (zonal_deriv n b l r).const_mul _

theorem term_continuous (n a b l : ℕ) :
    Continuous (fun p : ℝ × ℝ => term n a b l p.1 p.2) := by
  have cw : Continuous (wave n l) := continuous_iff_continuousAt.mpr fun t =>
    (wave_deriv n l t).continuousAt
  have cz : Continuous (zonal n b l) := continuous_iff_continuousAt.mpr fun r =>
    (zonal_deriv n b l r).continuousAt
  exact (continuous_const.mul (cw.comp continuous_fst)).mul (cz.comp continuous_snd)

theorem term_equation (hn : 0 < n) (l : ℕ) (t r : ℝ) :
    diffusion n r * term n 0 2 l t r + drift n r * term n 0 1 l t r =
      term n 1 0 l t r := by
  unfold term
  linear_combination wave n l t * (zonal_equation hn l r)

end YauGap.Heat
