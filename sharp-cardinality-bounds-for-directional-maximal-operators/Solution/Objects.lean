module

public import Mathlib

@[expose] public section

namespace PalomarR411

open Filter MeasureTheory FourierTransform
open scoped Classical ENNReal NNReal Topology

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Hilb (n : ℕ) := Lp ℂ 2 (volume : Measure (E n))
variable {n m k q : ℕ}

def a (n : ℕ) : ℝ := ((n : ℝ) - 2) / (2 * (n - 1 : ℝ))
def e (n : ℕ) (p : ℝ) : ℝ := ((n : ℝ) / p - 1) / (n - 1 : ℝ)
def power (N : ℕ) (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((N : ℝ) ^ r)

def comparable (c C : ℝ) (x y : ℝ≥0∞) : Prop :=
  ENNReal.ofReal c * y ≤ x ∧ x ≤ ENNReal.ofReal C * y

/-- At 1 the target is weak L¹. All other target exponents here are strong. -/
def outputSize (p : ℝ) (g : E n → ℝ≥0∞) : ℝ≥0∞ :=
  if AEMeasurable g volume then
    if p = 1 then
      ⨆ s : {s : ℝ // 0 < s}, ENNReal.ofReal s.val * volume {x | ENNReal.ofReal s.val < g x}
    else eLpNorm g (ENNReal.ofReal p) volume
  else ⊤

def opSize (p : ℝ) (T : (E n → ℂ) → E n → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ f : Lp ℂ (ENNReal.ofReal p) (volume : Measure (E n)),
    ⨆ (_ : ‖f‖ ≤ 1), outputSize p (T f)

def tail (v : E n) (f : E n → ℂ) (x : E n) (r : ℝ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ t : ℝ in {t | r < |t|}, f (x - t • v) / (t : ℂ)

inductive LineOp where
  | maximal | hilbert | truncated

def line (v : E n) (f : E n → ℂ) (x : E n) : LineOp → ℝ≥0∞
  | .maximal => ⨆ r : {r : ℝ // 0 < r},
      (∫⁻ t in Set.Icc (-r.val) r.val, ‖f (x - t • v)‖ₑ) / ENNReal.ofReal (2 * r.val)
  | .hilbert =>
      if ∃ z : ℂ, Tendsto (tail v f x) (𝓝[>] 0) (𝓝 z) then
        ‖limUnder (𝓝[>] 0) (tail v f x)‖ₑ
      else ⊤
  | .truncated => ⨆ r : {r : ℝ // 0 < r}, ‖tail v f x r.val‖ₑ

def lineSize (n N : ℕ) (p : ℝ) (T : LineOp) : ℝ≥0∞ :=
  ⨆ V : {V : Finset (E n) // V.card ≤ N ∧ (0 : E n) ∉ V},
    opSize p (fun f x => ⨆ v : ↥V.val, line v.val f x T)

def symbolCost (n : ℕ) (M : Fin q → ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ i : Fin q, ⨆ j : Fin (n + 1), ⨆ s : {s : ℝ // s ≠ 0},
    ENNReal.ofReal (|s.val| ^ j.val) * ‖iteratedDeriv j.val (M i) s.val‖ₑ

def smoothSymbols (n : ℕ) (M : Fin q → ℝ → ℂ) : Prop :=
  ∀ i, ContDiffOn ℝ n (M i) (Set.Iio 0) ∧ ContDiffOn ℝ n (M i) (Set.Ioi 0)

def multiplierAbs (v : E n) (m₀ : ℝ → ℂ) (f : Hilb n) (x : E n) : ℝ≥0∞ :=
  let g : E n → ℂ := fun ξ => m₀ (inner ℝ ξ v) * (𝓕 f) ξ
  if h : MemLp g 2 volume then ‖(𝓕⁻ (h.toLp g)) x‖ₑ else ⊤

def symbolMax (V : Fin q → E n) (M : Fin q → ℝ → ℂ) (f : Hilb n) : ℝ≥0∞ :=
  eLpNorm (fun x => ⨆ i : Fin q, multiplierAbs (V i) (M i) f x) 2 volume

abbrev Plane (k m : ℕ) := {W : Submodule ℝ (E m) // Module.finrank ℝ W = k}

def planeAverage (W : Plane k m) (s : ℝ) (f : E m → ℂ) (x : E m) : ℝ≥0∞ :=
  (∫⁻ y in Metric.ball (0 : W.val) s, ‖f (x + (y : E m))‖ₑ) /
    (volume (Metric.ball (0 : E k) 1) * ENNReal.ofReal s ^ k)

def planeSize (m k N : ℕ) (p : ℝ) (S : Set ℝ) : ℝ≥0∞ :=
  ⨆ planes : {V : Finset (Plane k m) // V.card ≤ N},
    opSize (n := m) p (fun f x =>
      ⨆ W : ↥planes.val, ⨆ s : S, planeAverage W.val s.val f x)

def alpha (d : ℕ) : ℝ := 1 - 1 / (d : ℝ)
def beta (d : ℕ) : ℝ := (alpha d + alpha (d - 1)) / 2

/-- The level and label data of the pruned partition tree of §2. -/
structure Tree (d b B q J u : ℕ) where
  root : Fin u
  depth : Fin u → ℕ
  kids : Fin u → Finset (Fin u)
  labels : Fin u → Finset (Fin q)
  levelZero : ∀ A, depth A = 0 ↔ A = root
  levels : ∀ A, depth A ≤ J
  nextLevel : ∀ A C, C ∈ kids A → depth C = depth A + 1
  parent : ∀ C, C ≠ root → ∃! A, C ∈ kids A
  branching : ∀ A, (kids A).card ≤ B
  allLabels : labels root = Finset.univ
  capacity : ∀ A, (labels A).card * b ^ depth A ≤ 2 * q
  prune : ∀ A, kids A = ∅ ↔ (labels A).card ≤ max d (2 * b)
  nested : ∀ A C, C ∈ kids A → labels C ⊆ labels A
  partition : ∀ A, (kids A).Nonempty → ∀ i ∈ labels A, ∃! C, C ∈ kids A ∧ i ∈ labels C

abbrev Op (n : ℕ) := Hilb n →ₗ[ℂ] Hilb n

def isMultiplier (T : Op n) : Prop :=
  ∃ σ : E n → ℂ, Measurable σ ∧ ∀ f : Hilb n,
    ∀ᵐ ξ ∂volume, (𝓕 (T f)) ξ = σ ξ * (𝓕 f) ξ

def isProjection (P : Op n) (mask : Set (E n)) : Prop :=
  MeasurableSet mask ∧ ∀ f : Hilb n,
    ∀ᵐ ξ ∂volume, (𝓕 (P f)) ξ = mask.indicator (fun η => (𝓕 f) η) ξ

/-- L² norm of the essential maximum, using all finite subfamilies of the parameter. -/
def familySize {R : Type*} (I : Finset (Fin q)) (T : Fin q → R → Op n) (f : Hilb n) : ℝ≥0∞ :=
  ⨆ F : Finset R, eLpNorm
    (fun x : E n => ⨆ i : ↥I, ⨆ r : ↥F, ‖(T i.val r.val f) x‖ₑ) 2 volume

def overlapBound (d q t : ℕ) (D : ℝ) : ℝ :=
  D * ((t : ℝ) ^ alpha d + (t : ℝ) ^ beta d * Real.log (2 + q : ℝ))

def levelCost (d q t : ℕ) (K : ℕ → ℝ≥0) : ℝ :=
  ((t : ℝ) ^ (alpha d / 2) + (t : ℝ) ^ (beta d / 2) * Real.sqrt (Real.log (2 + q : ℝ))) *
    (K ⌈2 * (q : ℝ) / t⌉₊ : ℝ)

def chart (V : Fin q → E n) : Prop :=
  ∃ i : Fin n, ∀ j, V j i = 1 ∧ ∀ l, |V j l| ≤ 1

end

end PalomarR411
