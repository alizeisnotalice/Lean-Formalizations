module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
The elementary part of the explicit window from Theorem 1.1 of the
manuscript.  The analytic STFT recovery argument is deliberately kept out
of this file: it requires a Fourier--Laplace uniqueness theorem and the
lattice selection construction.
-/

namespace R551

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def radius {d : ℕ} (x : Space d) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

def decay {d : ℕ} (x : Space d) : ℝ :=
  Real.sqrt (radius x) + radius x * (1 - Real.cos (Real.log (radius x)))

def phase {d : ℕ} (x : Space d) : ℝ := radius x ^ (3 / 2 : ℝ)

def explicitWindow {d : ℕ} (x : Space d) : ℝ :=
  Real.exp (-decay x) * (2 + Real.cos (phase x))

theorem radius_pos {d : ℕ} (x : Space d) : 0 < radius x := by
  apply Real.sqrt_pos.2
  positivity

theorem radius_neg {d : ℕ} (x : Space d) : radius (-x) = radius x := by
  unfold radius
  simp

theorem decay_neg {d : ℕ} (x : Space d) : decay (-x) = decay x := by
  unfold decay
  rw [radius_neg]

theorem phase_neg {d : ℕ} (x : Space d) : phase (-x) = phase x := by
  unfold phase
  rw [radius_neg]

theorem phase_radial {d : ℕ} {x y : Space d} (h : ‖x‖ = ‖y‖) :
    phase x = phase y := by
  unfold phase radius
  rw [h]

theorem decay_radial {d : ℕ} {x y : Space d} (h : ‖x‖ = ‖y‖) :
    decay x = decay y := by
  unfold decay radius
  rw [h]

theorem oscillatory_factor_ge_one {d : ℕ} (x : Space d) :
    1 ≤ 2 + Real.cos (phase x) := by
  have h := Real.neg_one_le_cos (phase x)
  linarith

theorem explicitWindow_pos {d : ℕ} (x : Space d) : 0 < explicitWindow x := by
  unfold explicitWindow
  apply mul_pos (Real.exp_pos _)
  linarith [oscillatory_factor_ge_one x]

theorem explicitWindow_ne_zero {d : ℕ} (x : Space d) : explicitWindow x ≠ 0 :=
  ne_of_gt (explicitWindow_pos x)

theorem explicitWindow_neg {d : ℕ} (x : Space d) :
    explicitWindow (-x) = explicitWindow x := by
  unfold explicitWindow
  rw [decay_neg, phase_neg]

theorem explicitWindow_radial {d : ℕ} {x y : Space d} (h : ‖x‖ = ‖y‖) :
    explicitWindow x = explicitWindow y := by
  unfold explicitWindow
  rw [decay_radial h, phase_radial h]

/-! The exponential envelope is bounded above by the first positive
factor in the manuscript. -/
theorem decay_lower_sqrt_radius {d : ℕ} (x : Space d) :
    Real.sqrt (radius x) ≤ decay x := by
  unfold decay
  have h : 0 ≤ 1 - Real.cos (Real.log (radius x)) := by
    linarith [Real.cos_le_one (Real.log (radius x))]
  nlinarith [radius_pos x]

theorem window_le_three_exp_neg_sqrt_radius {d : ℕ} (x : Space d) :
    explicitWindow x ≤ 3 * Real.exp (- Real.sqrt (radius x)) := by
  unfold explicitWindow
  have hosc : 0 ≤ 2 + Real.cos (phase x) := by
    linarith [oscillatory_factor_ge_one x]
  have hosc' : 2 + Real.cos (phase x) ≤ 3 := by
    linarith [Real.cos_le_one (phase x)]
  have hdec : -decay x ≤ -Real.sqrt (radius x) := by
    linarith [decay_lower_sqrt_radius x]
  have hexp : Real.exp (-decay x) ≤ Real.exp (-Real.sqrt (radius x)) :=
    Real.exp_le_exp.mpr hdec
  nlinarith [Real.exp_pos (-decay x), Real.exp_pos (-Real.sqrt (radius x))]

end

end R551
