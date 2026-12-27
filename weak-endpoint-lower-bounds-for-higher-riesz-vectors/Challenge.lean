module

public import Mathlib

/-! # Weak endpoint lower bounds for higher Riesz vectors
Statement targets for Hexagon 2612.07585v1. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace PalomarR356

/-- The physical Euclidean space, with its usual Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The unit sphere with its induced Borel structure. -/
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Space d) 1

/-- Surface measure divided by the total area of the sphere. -/
def ν (d : ℕ) : Measure (Sphere d) :=
  let σ := (volume : Measure (Space d)).toSphere
  (σ Set.univ)⁻¹ • σ

variable {d n : ℕ}

/-- A degree-k spherical harmonic represented by its homogeneous harmonic polynomial
on the whole ambient space. The values on the sphere determine this representative. -/
def Harmonic (k : ℕ) (P : Space d → ℝ) : Prop :=
  (∃ Q : MvPolynomial (Fin d) ℝ, Q.IsHomogeneous k ∧
     ∀ x : Space d, P x = MvPolynomial.eval (fun i => x i) Q) ∧
  InnerProductSpace.laplacianWithin P Set.univ = 0

/-- All list entries are real spherical harmonics of the same degree. -/
def HarmonicList (k : ℕ) (Y : Fin n → Space d → ℝ) : Prop :=
  ∀ j, Harmonic k (Y j)

/-- An orthogonal spanning family with squared norms 1/n for probability surface measure. -/
def NormalizedBasis (k : ℕ) (Y : Fin n → Space d → ℝ) : Prop :=
  0 < n ∧ HarmonicList k Y ∧
  (∀ i j, (∫ x : Sphere d, Y i x * Y j x ∂ν d) =
    if i = j then (n : ℝ)⁻¹ else 0) ∧
  ∀ P : Space d → ℝ, Harmonic k P →
    ∃ a : Fin n → ℝ, ∀ x : Sphere d, P x = ∑ j, a j * Y j x

/-- The dimension-dependent point-mass coefficient. -/
def D (d k : ℕ) : ℝ :=
  2 * Real.Gamma (((d : ℝ) + k) / 2) /
    ((d : ℝ) * Real.Gamma ((d : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2))

/-- The real homogeneous convolution kernel away from its singularity. -/
def kernel (k : ℕ) (P : Space d → ℝ) (x : Space d) : ℝ :=
  Real.Gamma (((d : ℝ) + k) / 2) /
    (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) *
    (‖x‖ ^ d)⁻¹ * P (‖x‖⁻¹ • x)

/-- The higher Riesz transform with the closed ball of radius ε removed. -/
def truncation (k : ℕ) (P : Space d → ℝ) (f : Space d → ℂ) (x : Space d) (ε : ℝ) : ℂ :=
  ∫ z in {z : Space d | ε < ‖z‖}, (kernel k P z : ℂ) * f (x - z)

/-- The three conventions for taking the length of the vector transform. -/
inductive Mode
  /-- Principal values in each component. -/
  | pv
  /-- One truncation radius shared by all components. -/
  | common
  /-- Independent truncation radii in each component. -/
  | separate

/-- Euclidean length of nonnegative extended-real components. -/
def lengthE (a : Fin n → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ j, a j ^ 2) ^ (1 / 2 : ℝ)

/-- Vector length for the chosen truncation convention, allowing infinite maximal values. -/
def transform (mode : Mode) (k : ℕ) (Y : Fin n → Space d → ℝ)
    (f : Space d → ℂ) (x : Space d) : ℝ≥0∞ :=
  let R := fun j => truncation k (Y j) f x
  match mode with
  | .pv => lengthE (fun j => ‖limUnder (𝓝[>] (0 : ℝ)) (R j)‖ₑ)
  | .common => ⨆ ε : ℝ, ⨆ _ : 0 < ε, lengthE (fun j => ‖R j ε‖ₑ)
  | .separate => lengthE (fun j => ⨆ ε : ℝ, ⨆ _ : 0 < ε, ‖R j ε‖ₑ)

/-- The weak L¹ quasi-norm defined with strict superlevel sets. -/
def weak (g : Space d → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : 0 < t, ENNReal.ofReal t * volume {x | ENNReal.ofReal t < g x}

/-- The endpoint operator constant on smooth compactly supported inputs of unit L¹ norm. -/
def endpoint (mode : Mode) (k : ℕ) (Y : Fin n → Space d → ℝ) : ℝ≥0∞ :=
  ⨆ f : Space d → ℂ, ⨆ _ : ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ eLpNorm f 1 volume = 1,
    weak (transform mode k Y f)

/-- The leading term in the large-dimension asymptotic for D. -/
def leadingTerm (k d : ℕ) : ℝ :=
  2 ^ (1 - (k : ℝ) / 2) * (d : ℝ) ^ ((k : ℝ) / 2 - 1) / Real.Gamma ((k : ℝ) / 2)

/-- Theorem 1.1. Every normalized basis gives an L² isometry and the three weak
constants dominate D in order. The ratio to the displayed leading term tends to one. -/
theorem vector_endpoint (k : ℕ) (hk : 1 ≤ k) :
    (∀ (d n : ℕ) (Y : Fin n → Space d → ℝ), max 2 k ≤ d → NormalizedBasis k Y →
      (∀ f : Space d → ℂ, MemLp f 2 volume →
        eLpNorm (transform .pv k Y f) 2 volume = eLpNorm f 2 volume) ∧
      endpoint .common k Y ≤ endpoint .separate k Y ∧
      endpoint .pv k Y ≤ endpoint .common k Y ∧
      ENNReal.ofReal (D d k) ≤ endpoint .pv k Y) ∧
    Tendsto (fun d => D d k / leadingTerm k d) atTop (𝓝 1) := by
  sorry

/-- The angular length of a finite list of harmonics. -/
def angular (Y : Fin n → Space d → ℝ) (x : Sphere d) : ℝ :=
  Real.sqrt (∑ j, (Y j x) ^ 2)

/-- Lemma 2.1. The exact weak norm of the vector kernel length is a lower
bound for each of the three operator constants. -/
theorem point_mass (k : ℕ) (hk : 1 ≤ k) (hd : max 2 k ≤ d)
    (Y : Fin n → Space d → ℝ) (hY : HarmonicList k Y) :
    let bound := ENNReal.ofReal (D d k * ∫ x, angular Y x ∂ν d)
    weak (fun x => lengthE (fun j => ‖kernel k (Y j) x‖ₑ)) = bound ∧
      ∀ mode, bound ≤ endpoint mode k Y := by
  sorry

/-- The largest spherical L¹ norm among harmonics of spherical supremum norm one. -/
def scalarSup (d k : ℕ) : ℝ :=
  sSup {z : ℝ | ∃ P : Space d → ℝ, Harmonic k P ∧
    (⨆ x : Sphere d, |P x|) = 1 ∧ z = ∫ x : Sphere d, |P x| ∂ν d}

/-- Proposition 4.1. The normalized scalar supremum has two-sided order d^(-1/2). -/
theorem scalar_order (k : ℕ) (hk : 1 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ d : ℕ, max 2 k ≤ d →
      c / Real.sqrt d ≤ scalarSup d k ∧ scalarSup d k ≤ C / Real.sqrt d := by
  sorry

/-- The strong Lᵖ operator norm on the whole unit sphere in Lᵖ. -/
def strong (mode : Mode) (p : ℝ) (k : ℕ) (Y : Fin n → Space d → ℝ) : ℝ≥0∞ :=
  ⨆ f : Space d → ℂ, ⨆ _ : MemLp f (ENNReal.ofReal p) volume ∧
      eLpNorm f (ENNReal.ofReal p) volume = 1,
    eLpNorm (transform mode k Y f) (ENNReal.ofReal p) volume

/-- Proposition 5.1. The supremum over dimensions for every choice of normalized
bases grows at least as (p−1)^(-k/2), uniformly throughout the stated interval. -/
theorem strong_growth (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (mode : Mode) (p : ℝ), 1 < p →
      p ≤ 1 + 1 / ((max 2 k : ℕ) : ℝ) →
      ∀ (n : ℕ → ℕ) (Y : ∀ d, Fin (n d) → Space d → ℝ),
      (∀ d, max 2 k ≤ d → NormalizedBasis k (Y d)) →
      ENNReal.ofReal (c * (p - 1) ^ (-(k : ℝ) / 2)) ≤
        ⨆ d : ℕ, ⨆ _ : max 2 k ≤ d, strong mode p k (Y d) := by
  sorry

end PalomarR356
