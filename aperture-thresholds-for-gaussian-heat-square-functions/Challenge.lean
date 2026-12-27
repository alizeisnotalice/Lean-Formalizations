module

public import Mathlib

@[expose] public section

/-!
# Aperture Thresholds for Gaussian Heat Square Functions

Peng, Tang and Zheng, Hexagon 2612.07293v2. The dimension is positive.
The input to the norm is any complex Lᵖ function. Time and spatial integration
of nonnegative energies use extended values.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace PTZ.R245

/-- The real Euclidean space of dimension d. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Density of the centered Gaussian of covariance 2t times the identity at positive t. -/
def kernel {d : ℕ} (t : ℝ) (z : Space d) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t))

/-- Complex heat evolution P_t f, with the identity at time zero. -/
def heat {d : ℕ} (f : Space d → ℂ) (t : ℝ) (x : Space d) : ℂ :=
  if t = 0 then f x else ∫ y : Space d, kernel t (x - y) • f y ∂volume

/-- Real heat evolution P_t g, with the identity at time zero. -/
def heatReal {d : ℕ} (g : Space d → ℝ) (t : ℝ) (x : Space d) : ℝ :=
  if t = 0 then g x else ∫ y : Space d, kernel t (x - y) * g y ∂volume

/-- Squared spatial gradient norm of P_t f, summing squared complex moduli. -/
def energy {d : ℕ} (f : Space d → ℂ) (t : ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, ‖fderiv ℝ (heat f t) x (EuclideanSpace.single i 1)‖ ^ 2

/-- Q(x,t) is the heat average at time λt of the spatial gradient energy at time t. -/
def Q {d : ℕ} (lam : ℝ) (f : Space d → ℂ) (t : ℝ) (x : Space d) : ℝ :=
  heatReal (energy f t) (lam * t) x

/-- Equation (1), with integration over the full positive time axis. -/
def square {d : ℕ} (lam : ℝ) (f : Space d → ℂ) (x : Space d) : ℝ≥0∞ :=
  (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Q lam f t x) ∂volume) ^ ((1 : ℝ) / 2)

/-- Output to input norm ratio for the square function. -/
def ratio {d : ℕ} (p lam : ℝ) (f : Space d → ℂ) : ℝ≥0∞ :=
  eLpNorm (square lam f) (ENNReal.ofReal p) volume / eLpNorm f (ENNReal.ofReal p) volume

/-- Strong operator norm on all nonzero complex Lᵖ classes. -/
def operatorNorm (p : ℝ) (d : ℕ) (lam : ℝ) : ℝ≥0∞ :=
  ⨆ (f : Space d → ℂ) (_ : MemLp f (ENNReal.ofReal p) volume)
    (_ : 0 < eLpNorm f (ENNReal.ofReal p) volume), ratio p lam f

/-- The threshold (p−1)/(2−p) for 1 < p < 2. -/
def threshold (p : ℝ) : ℝ := (p - 1) / (2 - p)

/-- The Gaussian witness f_d(x) = exp(−|x|²/2). -/
def gaussian (d : ℕ) (x : Space d) : ℂ := (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)

/-- The coefficient p[(p−1)−λ(2−p)] of the subcaloric energy estimate. -/
def eta (p lam : ℝ) : ℝ := p * ((p - 1) - lam * (2 - p))

/-- Theorem 2.1, criterion (2) for each nonnegative aperture below p = 2. -/
theorem theorem_2_1_threshold (p lam : ℝ) (hp : 1 < p) (hp₂ : p < 2) (hl : 0 ≤ lam) :
    (⨆ (d : ℕ) (_ : 0 < d), operatorNorm p d lam) < ∞ ↔ lam < threshold p := by
  sorry

/-- Theorem 2.1, explicit subcritical estimate for every admissible p₀ and every Lᵖ input. -/
theorem theorem_2_1_explicit (p lam p₀ : ℝ) (hp : 1 < p) (hp₂ : p < 2)
    (hl : 0 ≤ lam) (hsub : lam < threshold p)
    (h₀ : 1 + lam / (1 + lam) < p₀) (h₁ : p₀ < p)
    (d : ℕ) (hd : 0 < d) (f : Space d → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume) :
    let r := p / p₀
    let q := p / 2
    eLpNorm (square lam f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((r / (r - 1)) ^ ((1 - q) / p₀) * eta p lam ^ (-(1 : ℝ) / 2)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  sorry

/-- The Gaussian test is in Lᵖ with positive norm and its ratio bounds the operator norm below. -/
theorem gaussian_test (p lam : ℝ) (hp : 1 < p) (hl : 0 ≤ lam) (d : ℕ) (hd : 0 < d) :
    MemLp (gaussian d) (ENNReal.ofReal p) volume ∧
    0 < eLpNorm (gaussian d) (ENNReal.ofReal p) volume ∧
    ratio p lam (gaussian d) ≤ operatorNorm p d lam := by
  sorry

/-- Theorem 2.1, critical d^(1/4) lower bound witnessed by the specified Gaussian. -/
theorem theorem_2_1_critical (p : ℝ) (hp : 1 < p) (hp₂ : p < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (c * (d : ℝ) ^ ((1 : ℝ) / 4)) ≤ ratio p (threshold p) (gaussian d) ∧
      ratio p (threshold p) (gaussian d) ≤ operatorNorm p d (threshold p) := by
  sorry

/-- Theorem 2.1, supercritical Gaussian lower bound with two positive constants depending
on p and λ only, for all sufficiently large dimensions. -/
theorem theorem_2_1_supercritical (p lam : ℝ) (hp : 1 < p) (hp₂ : p < 2)
    (hl : threshold p < lam) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (c * Real.exp (c' * d)) ≤ ratio p lam (gaussian d) ∧
      ratio p lam (gaussian d) ≤ operatorNorm p d lam := by
  sorry

/-- Theorem 2.1, a single bound for all dimensions and all nonnegative apertures at fixed p ≥ 2. -/
theorem theorem_2_1_uniform (p : ℝ) (hp : 2 ≤ p) :
    (⨆ (d : ℕ) (_ : 0 < d) (lam : ℝ) (_ : 0 ≤ lam), operatorNorm p d lam) < ∞ := by
  sorry

/-- Theorem 2.1, exact norm and the energy identity on every L² input. -/
theorem theorem_2_1_two (d : ℕ) (hd : 0 < d) (lam : ℝ) (hl : 0 ≤ lam) :
    operatorNorm 2 d lam = ENNReal.ofReal (1 / Real.sqrt 2) ∧
    ∀ f : Space d → ℂ, MemLp f 2 volume →
      eLpNorm (square lam f) 2 volume ^ 2 = eLpNorm f 2 volume ^ 2 / 2 := by
  sorry

/-- The averaged squared heat solution F(x,t). -/
def F {d : ℕ} (lam : ℝ) (f : Space d → ℂ) (t : ℝ) (x : Space d) : ℝ :=
  heatReal (fun y => ‖heat f t y‖ ^ 2) (lam * t) x

/-- Squared Euclidean gradient norm of a real scalar function. -/
def gradSq {d : ℕ} (u : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2

/-- The spatial Laplacian computed along the coordinate vectors. -/
def laplacian {d : ℕ} (u : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1))
    x (EuclideanSpace.single i 1)

/-- The operator (1+λ)Δ−∂ₜ used in Section 4. -/
def evolution {d : ℕ} (lam : ℝ) (u : ℝ → Space d → ℝ) (t : ℝ) (x : Space d) : ℝ :=
  (1 + lam) * laplacian (u t) x - deriv (fun s => u s x) t

/-- Equation (3), the pointwise Gaussian comparison for Schwartz data. -/
theorem gaussian_comparison (d : ℕ) (hd : 0 < d) (f : SchwartzMap (Space d) ℂ)
    (lam t p₀ : ℝ) (hl : 0 ≤ lam) (ht : 0 < t) (hp : 1 < p₀) (hp₂ : p₀ ≤ 2)
    (hgap : lam / (1 + lam) ≤ p₀ - 1) (x : Space d) :
    F lam f t x ≤ heatReal (fun y => ‖f y‖ ^ p₀) ((1 + lam) * t) x ^ (2 / p₀) := by
  sorry

/-- Equation (4), the exact heat identity and the spatial gradient estimate. -/
theorem energy_identity (d : ℕ) (hd : 0 < d) (f : SchwartzMap (Space d) ℂ)
    (lam t : ℝ) (hl : 0 ≤ lam) (ht : 0 < t) (x : Space d) :
    evolution lam (F lam f) t x = 2 * Q lam f t x ∧
    gradSq (F lam f t) x ≤ 4 * F lam f t x * Q lam f t x := by
  sorry

/-- Equation (5), the regularized chain rule and its lower estimate for 1 < p < 2. -/
theorem regularized_energy (d : ℕ) (hd : 0 < d) (f : SchwartzMap (Space d) ℂ)
    (lam t p ε : ℝ) (hl : 0 ≤ lam) (ht : 0 < t) (hp : 1 < p) (hp₂ : p < 2)
    (he : 0 < ε) (x : Space d) :
    let q := p / 2
    let u := fun s y => (F lam f s y + ε) ^ q - ε ^ q
    let v := F lam f t x + ε
    evolution lam u t x =
      2 * q * v ^ (q - 1) * Q lam f t x +
        (1 + lam) * q * (q - 1) * v ^ (q - 2) * gradSq (F lam f t) x ∧
    eta p lam * v ^ (q - 1) * Q lam f t x ≤ evolution lam u t x := by
  sorry

/-- F^(q−1)Q with the zero and infinite conventions at F = 0. -/
def weightedEnergy (q v w : ℝ) : ℝ≥0∞ :=
  if v = 0 then (if 0 < w then ∞ else 0) else ENNReal.ofReal (v ^ (q - 1) * w)

/-- Equation (6), integrated subcritical energy over space and all positive times. -/
theorem integrated_energy (d : ℕ) (hd : 0 < d) (f : SchwartzMap (Space d) ℂ)
    (lam p : ℝ) (hl : 0 ≤ lam) (hp : 1 < p) (hp₂ : p < 2) (hsub : lam < threshold p) :
    (∫⁻ x : Space d, ∫⁻ t in Set.Ioi (0 : ℝ),
      weightedEnergy (p / 2) (F lam f t x) (Q lam f t x) ∂volume) ≤
        ENNReal.ofReal (1 / eta p lam) * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume ^ p := by
  sorry

/-- Equation (7), the exact second Gaussian convolution for the lower-bound test. -/
theorem gaussian_formula (d : ℕ) (hd : 0 < d) (lam t : ℝ) (hl : 0 ≤ lam) (ht : 0 < t)
    (x : Space d) :
    let u := 1 + 2 * t
    let v := 1 + (2 + 4 * lam) * t
    let R := ‖x‖ ^ 2
    Q lam (gaussian d) t x / ‖gaussian d x‖ ^ 2 =
      Real.exp (-(d : ℝ) / 2 * (Real.log u + Real.log v) + R * (1 - 1 / v)) *
        (R / v ^ 2 + 2 * d * lam * t / (u * v)) := by
  sorry

end PTZ.R245

end
