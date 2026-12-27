module

public import Mathlib

@[expose] public section

namespace PalomarQ24
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace BigOperators ContDiff
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev PlaneL2 := Lp (α := Plane) ℂ 2 volume

def wave (x ξ : Plane) : ℂ := Complex.exp ((↑(2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I)
def band (a b : ℝ) : Set Plane := {ξ | a < ‖ξ‖ ∧ ‖ξ‖ ≤ b}
def supportedAE (g : PlaneL2) (B : Set Plane) : Prop :=
  ∀ᵐ ξ ∂volume, ξ ∉ B → g ξ = 0

def partialAnnular (g : PlaneL2) (u : ℝ) (x : Plane) : ℂ :=
  ∫ ξ in band 1 (1 + u), g ξ * wave x ξ

def fourier (f : PlaneL2) : PlaneL2 := Lp.fourierTransformₗᵢ Plane ℂ f

def spherical (f : PlaneL2) (R : ℝ) (x : Plane) : ℂ :=
  ∫ ξ in Metric.closedBall (0 : Plane) R, fourier f ξ * wave x ξ

def meshStep (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℝ))
def squareSide (j : ℕ) : ℝ := (meshStep j) ^ (-(1 / 2 : ℝ))
def mesh (j : ℕ) (k : ℕ) : ℝ := k * meshStep j
def meshIndices (j : ℕ) : Finset ℕ := Finset.range (2^j + 1)
def square (j : ℕ) (k : Fin 2 → ℤ) : Set Plane :=
  {x | ∀ i, squareSide j * (k i : ℝ) ≤ x i ∧
    x i < squareSide j * ((k i : ℝ) + 1)}
def squareCenter (j : ℕ) (k : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 (fun i => squareSide j * ((k i : ℝ) + 1/2))
def squareWeight (j : ℕ) (k : Fin 2 → ℤ) (x : Plane) : ℝ :=
  (1 + ‖x - squareCenter j k‖ / squareSide j)^4

def maxMeshSquare (j : ℕ) (g : PlaneL2) (x : Plane) : ℝ≥0∞ :=
  (meshIndices j).sup (fun k => ENNReal.ofReal (‖partialAnnular g (mesh j k) x‖^2))

def maxLocalSquare (j : ℕ) (g : PlaneL2)
    (lists : (Fin 2 → ℤ) → Finset ℕ) (x : Plane) : ℝ≥0∞ :=
  ⨆ k : Fin 2 → ℤ, (square j k).indicator
    (fun y => (lists k).sup (fun n => ENNReal.ofReal (‖partialAnnular g (mesh j n) y‖^2))) x

def angle (ξ : Plane) : ℝ :=
  let t := Complex.arg ⟨ξ 0, ξ 1⟩
  if t < 0 then t + 2 * Real.pi else t

def arcCount (j : ℕ) : ℕ := ⌈100 * squareSide j⌉₊
def angularSector (j : ℕ) (k : Fin (arcCount j)) : Set Plane :=
  {ξ | 2*Real.pi*(k : ℝ)/(arcCount j : ℝ) ≤ angle ξ ∧
    angle ξ < 2*Real.pi*((k : ℝ)+1)/(arcCount j : ℝ)}
def arcAngle (j : ℕ) (k : Fin (arcCount j)) : ℝ :=
  2 * Real.pi * ((k : ℝ) + 1/2) / (arcCount j : ℝ)

/-- Variation of a finite strictly increasing sequence of mesh radii, with the
first value measured from zero. All finite lengths, including one point, are tested. -/
def differences {X : Type*} (r : ℝ) (F : X→ℂ) : List X→ℝ≥0∞
  | [] => 0
  | [_] => 0
  | u::v::l => ENNReal.ofReal (‖F v-F u‖^r)+differences r F (v::l)

def firstAndDifferences {X : Type*} (r : ℝ) (F : X→ℂ) : List X→ℝ≥0∞
  | []=>0
  | u::l=>ENNReal.ofReal (‖F u‖^r)+differences r F (u::l)

def admissibleRadii (j : ℕ) : Finset ℝ := (meshIndices j).image (mesh j)

def variationSquare (j : ℕ) (r : ℝ) (F : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ a : {l : List {u : ℝ // u∈admissibleRadii j} // l.Pairwise (fun u v=>u.val<v.val)},
    (firstAndDifferences r (fun u=>F u.val) a.val)^(2/r)

def smoothRadialCut (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ tsupport ρ ⊆ Ioo (1/2) 3 ∧ ∀ t ∈ Icc 1 2, ρ t = 1

def smoothAngleCut (γ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ γ ∧ tsupport γ ⊆ Ioo (-1) 1 ∧
    ∀ t ∈ Icc (-Real.pi/100) (Real.pi/100), γ t = 1

def angularMultiplier (ρ γ : ℝ → ℝ) (j : ℕ) (k : Fin (arcCount j)) (ξ : Plane) : ℝ :=
  let a := arcAngle j k
  let z : ℂ := ⟨ξ 0 * Real.cos a + ξ 1 * Real.sin a,
    -ξ 0 * Real.sin a + ξ 1 * Real.cos a⟩
  ρ ‖ξ‖ * γ (squareSide j * Complex.arg z)

def angularProjection (ρ γ : ℝ → ℝ) (j : ℕ) (k : Fin (arcCount j))
    (h : PlaneL2) (x : Plane) : ℂ :=
  ∫ ξ, (angularMultiplier ρ γ j k ξ : ℂ) * fourier h ξ * wave x ξ

def squaredEnergy (g : PlaneL2) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (‖g x‖^2)
def weightedFourierEnergy (α : ℝ) (f : PlaneL2) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (‖fourier f ξ‖^2 * (1+max 0 (Real.log ‖ξ‖))^(1+α))
def localLog (α : ℝ) (f : PlaneL2) : Prop :=
  ∀ φ : Plane → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∃ h : MemLp (fun x => φ x * f x) 2 volume,
      weightedFourierEnergy α (h.toLp _) < (∞ : ℝ≥0∞)

def unitRadiusSquare (f : PlaneL2) (n : ℕ) (x : Plane) : ℝ≥0∞ :=
  ⨆ R : Set.Icc ((n:ℝ)+1) ((n:ℝ)+2),
    ENNReal.ofReal (‖spherical f R x - spherical f ((n:ℝ)+1) x‖^2)

/-- (1), finite maximal bound, with the endpoint k=2^J included. -/
theorem theorem_1_1 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ J : ℕ, 1 ≤ J → ∀ g : PlaneL2, supportedAE g (band 1 2) →
        (∫⁻ x, maxMeshSquare J g x) ≤
          ENNReal.ofReal (C^2 * ((J : ℝ)+1)^(1+2*ε)) * squaredEnergy g := by sorry

/-- Both global and local alternatives, through all real radii. -/
theorem corollary_1_2 (f : PlaneL2)
    (h : ∃ α : ℝ, 0 < α ∧ (weightedFourierEnergy α f < (∞ : ℝ≥0∞) ∨ localLog α f)) :
    ∀ᵐ x ∂volume, Tendsto (fun R : ℝ => spherical f R x) atTop (𝓝 (f x)) := by sorry

/-- (3), each physical square has independently chosen lists. -/
theorem proposition_2_1 :
    ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, 0 < C ∧
      ∀ j K : ℕ, 1 ≤ j → 1 ≤ K → ∀ g : PlaneL2, supportedAE g (band 1 2) →
      ∀ lists : (Fin 2 → ℤ) → Finset ℕ,
        (∀ k, lists k ⊆ meshIndices j ∧ (lists k).card ≤ K) →
        (∫⁻ x, maxLocalSquare j g lists x) ≤
          ENNReal.ofReal (C^2 * (K:ℝ)^(2*σ)) * squaredEnergy g := by sorry

/-- (4), first jump from zero included. -/
theorem lemma_2_2 :
    ∀ r : ℝ, 2 < r → ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ k : Fin (arcCount j), ∀ g : PlaneL2,
        supportedAE g (band 1 2 ∩ angularSector j k) →
        (∫⁻ x, variationSquare j r (fun u => partialAnnular g u x)) ≤
          ENNReal.ofReal (C^2) * squaredEnergy g := by sorry

/-- The fixed smooth cutoffs of §2.2 exist; the one constant controls both (5). -/
theorem lemma_2_3 :
    ∃ ρ γ : ℝ → ℝ, smoothRadialCut ρ ∧ smoothAngleCut γ ∧
      ∃ C : ℝ, 0 < C ∧
        (∀ j : ℕ, 1 ≤ j → ∀ k : Fin 2 → ℤ, ∀ h : PlaneL2, supportedAE h (square j k) →
          (∑ θ : Fin (arcCount j), ∫⁻ x,
            ENNReal.ofReal (squareWeight j k x * ‖angularProjection ρ γ j θ h x‖^2)) ≤
              ENNReal.ofReal C * squaredEnergy h) ∧
        (∀ j : ℕ, 1 ≤ j → ∀ x : Plane,
          (∑' k : Fin 2 → ℤ, ENNReal.ofReal ((squareWeight j k x)⁻¹)) ≤ ENNReal.ofReal C) := by sorry

/-- (6), arbitrary measurable sparse set and genuine thin Fourier band. -/
theorem proposition_3_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ B : Set Plane, MeasurableSet B →
        (∀ k, volume (B ∩ square j k) ≤ ENNReal.ofReal (δ * squareSide j ^ 2)) →
        ∀ U : PlaneL2, ∀ R : ℝ, 1 ≤ R → R + meshStep j ≤ 2 →
          supportedAE (fourier U) (band R (R + meshStep j)) →
          (∫⁻ x in B, ENNReal.ofReal (‖U x‖^2)) ≤
            ENNReal.ofReal (C*(1+(j:ℝ))*Real.sqrt δ) * squaredEnergy U := by sorry

/-- Dyadic radii for every L² function, no logarithmic condition. -/
theorem lemma_5_1 (f : PlaneL2) : ∀ᵐ x ∂volume,
    Tendsto (fun j : ℕ => spherical f ((2:ℝ)^j) x) atTop (𝓝 (f x)) := by sorry

/-- (13), actual supremum over all real radii and exact factor. -/
theorem lemma_5_2 (f : PlaneL2) {T : ℝ} (hT : 0 < T) :
    (∑' n, ∫⁻ x in Metric.closedBall (0:Plane) T, unitRadiusSquare f n x) ≤
      ENNReal.ofReal (8*Real.sqrt 2*T) * squaredEnergy f := by sorry

end
end PalomarQ24
