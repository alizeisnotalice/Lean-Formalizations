module

public import Mathlib

@[expose] public section

namespace PalomarQ20

open MeasureTheory
open scoped Classical RealInnerProductSpace ENNReal

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

def Acute (S : Set (Vec d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → 0 < ⟪x - y, z - y⟫

noncomputable def acuteMaximum (d : ℕ) : ℕ∞ :=
  ⨆ S : Set (Vec d), ⨆ (_ : Acute S), S.encard

theorem theorem_1_1 (d : ℕ) (hd : 2 ≤ d) :
    2000 * acuteMaximum d < 1999 * (2 : ℕ∞) ^ d := by
  sorry

/- The first change of coordinates. M represents the original inner product. -/
noncomputable def hull (S : Finset (Vec d)) : Set (Vec d) :=
  convexHull ℝ (S : Set (Vec d))

noncomputable def halfDifference (S : Finset (Vec d)) : Set (Vec d) :=
  {z | ∃ x ∈ hull S, ∃ y ∈ hull S, z = (1 / 2 : ℝ) • (x - y)}

def Normalized (S : Finset (Vec d)) (M : Vec d →ₗ[ℝ] Vec d) : Prop :=
  2 ≤ d ∧ 2 ≤ S.card ∧ (interior (hull S)).Nonempty ∧
  (∀ x y, ⟪x, M y⟫ = ⟪M x, y⟫) ∧ (∀ x, x ≠ 0 → 0 < ⟪x, M x⟫) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → 0 < ⟪x - y, M (z - y)⟫) ∧
  (∀ a : Vec d, (∫ u in halfDifference S, ⟪a, u⟫ ^ 2) =
    volume.real (halfDifference S) * ‖a‖ ^ 2)

noncomputable def mass (S : Finset (Vec d)) : ℝ := (S.card : ℝ) / 2 ^ d

noncomputable def spread (f : ℝ) : ℝ :=
  max (f - 1 / 2) (max (6 * f / 5 - 611 / 1000) (7 * f / 5 - 373 / 500))

theorem lemma_2_1 (S : Finset (Vec d)) (M : Vec d →ₗ[ℝ] Vec d) (hS : Normalized S M)
    (H : Finset (Vec d)) (hH : H ⊆ S) (a : Vec d) (ha : ‖a‖ = 1) (c : ℝ) :
    Real.sqrt 2 * (∑ p ∈ H, |⟪a, p⟫ - c|) / 2 ^ d ≥ spread (mass H) := by
  sorry

abbrev Edges (d : ℕ) := Finset (Vec d × Vec d)

def Matching (S : Finset (Vec d)) (A : Edges d) : Prop :=
  (∀ e ∈ A, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2) ∧
  (∀ e ∈ A, ∀ g ∈ A, e ≠ g → e.1 ≠ g.1 ∧ e.1 ≠ g.2 ∧ e.2 ≠ g.1 ∧ e.2 ≠ g.2)

noncomputable def endpointMass (A : Edges d) : ℝ := 2 * (A.card : ℝ) / 2 ^ d

theorem lemma_2_2 (S : Finset (Vec d)) (M : Vec d →ₗ[ℝ] Vec d) (hS : Normalized S M)
    (A : Edges d) (hA : Matching S A) (n : Vec d) (hn : ‖n‖ = 1) :
    (∑ e ∈ A, ⟪n, e.2 - e.1⟫) / 2 ^ d ≤
      (2 - mass S + endpointMass A) * Real.sqrt 3 / 2 := by
  sorry

noncomputable def secondSpread (f : ℝ) : ℝ :=
  4 * ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..f, (Real.log (1 - u)) ^ 2) - f

noncomputable def projectedVariance (S : Finset (Vec d)) (e : Vec d) : ℝ :=
  let m := (∑ p ∈ S, ⟪e, p⟫) / (S.card : ℝ)
  (∑ p ∈ S, (⟪e, p⟫ - m) ^ 2) / (S.card : ℝ)

theorem lemma_2_3 (S : Finset (Vec d)) (M : Vec d →ₗ[ℝ] Vec d) (hS : Normalized S M)
    (H : Finset (Vec d)) (hH : H ⊆ S) (e : Vec d) (he : ‖e‖ = 1) (c : ℝ) :
    (∑ p ∈ H, (⟪e, p⟫ - c) ^ 2) / 2 ^ d ≥ secondSpread (mass H) ∧
    mass S * projectedVariance S e ≤ 4 / mass S - mass S := by
  sorry

theorem proposition_3_1 (S : Finset (Vec d)) (M : Vec d →ₗ[ℝ] Vec d) (hS : Normalized S M)
    (A : Edges d) (hA : Matching S A) (n : Vec d) (hn : ‖n‖ = 1)
    (θ : ℝ) (ht : θ < Real.pi / 2)
    (hang : ∀ e ∈ A, InnerProductGeometry.angle (e.2 - e.1) n ≤ θ)
    (hf : 1 / 2 < endpointMass A) :
    spread (endpointMass A) ≤ Real.sqrt 6 * (2 - mass S + endpointMass A) * Real.tan θ ∧
    (θ ≤ Real.pi / 4 →
      secondSpread (endpointMass A) ≤ 8 * (4 / mass S - mass S) * Real.sin θ ^ 2) := by
  sorry

noncomputable def beta (f : ℝ) : ℝ :=
  let z := spread f ^ 2 / (6 * (1 + f + 1 / 2000) ^ 2)
  let v := max (secondSpread f) 0 / (2403 / 100)
  max (2 * z / (4 + z)) (v / 2 + 3 * v ^ 2 / 8)

/- The second change of coordinates and surface area in Euclidean units. -/
noncomputable def area (C : Set (Vec d)) : Measure (Vec d) :=
  (volume (Metric.ball (0 : Vec (d - 1)) 1) / (2 : ℝ≥0∞) ^ (d - 1)) •
    (μH[(d : ℝ) - 1] : Measure (Vec d)).restrict (frontier C)

def Packing (S : Finset (Vec d)) (M T : Vec d →ₗ[ℝ] Vec d) (C : Set (Vec d)) : Prop :=
  Normalized S M ∧ (∃ r : ℝ, 0 < r ∧ T = r • M) ∧
    C = T '' halfDifference S ∧ area C Set.univ = volume C

noncomputable def mu (C : Set (Vec d)) : Measure (Vec d) :=
  (volume C)⁻¹ • (volume : Measure (Vec d))

noncomputable def surfaceLaw (C : Set (Vec d)) : Measure (Vec d) :=
  (volume C)⁻¹ • area C

noncomputable def supportValue (C : Set (Vec d)) (w : Vec d) : ℝ :=
  sSup ((fun y => ⟪w, y⟫) '' C)

noncomputable def arrows (S : Finset (Vec d)) (T : Vec d →ₗ[ℝ] Vec d)
    (C : Set (Vec d)) (x : Vec d) : Edges d :=
  (S.product S).filter (fun e => x - T (e.2 - e.1) ∈ interior C)

theorem lemma_4_1 (S : Finset (Vec d)) (M T : Vec d →ₗ[ℝ] Vec d) (C : Set (Vec d))
    (hp : Packing S M T C) (x : Vec d) (hx : x ∉ C) :
    Matching S (arrows S T C x) ∧
    ∀ e ∈ arrows S T C x,
      let w := e.2 - e.1
      let ω := ‖w‖⁻¹ • w
      let y := x - T w
      let l := ⟪ω, x⟫ - supportValue C ω
      l = supportValue C (-ω) + ⟪ω, y⟫ ∧
      Metric.infDist y (frontier C) ≤ l ∧ l ≤ Metric.infDist x C := by
  sorry

noncomputable def tangentRadius (C : Set (Vec d)) (y : Vec d) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ n : Vec d, ‖n‖ = 1 ∧ (∀ z ∈ C, ⟪n, z - y⟫ ≤ 0) ∧
    Metric.closedBall (y - r • n) r ⊆ C}

noncomputable def radiusTail (C : Set (Vec d)) (v : ℝ) : ℝ≥0∞ :=
  surfaceLaw C {y | v ≤ tangentRadius C y}

noncomputable def rayMeasure : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))

theorem lemma_4_2 (S : Finset (Vec d)) (M T : Vec d →ₗ[ℝ] Vec d) (C : Set (Vec d))
    (hp : Packing S M T C) (v : ℝ) (hv : 0 ≤ v) :
    (∫ y, tangentRadius C y ∂(surfaceLaw C)) = 1 ∧
    (∫ y, min (tangentRadius C y) v ∂(surfaceLaw C)) ≥ 1 - Real.exp (-v) ∧
    (radiusTail C v).toReal ≥ 1 - v ∧
    ((mu C).restrict (interior C)).map (fun x => Metric.infDist x (frontier C)) =
      rayMeasure.withDensity (radiusTail C) ∧
    (∃ g : ℝ → ℝ≥0∞, Measurable g ∧
      (∀ᵐ s ∂rayMeasure, g s ≤ ENNReal.ofReal (Real.exp s)) ∧
      ((mu C).restrict Cᶜ).map (fun x => Metric.infDist x C) = rayMeasure.withDensity g) := by
  sorry

noncomputable def hit (C : Set (Vec d)) (t : ℝ) (x : Vec d) : ℝ :=
  (ProbabilityTheory.stdGaussian (Vec d)).real {g | x + t • g ∈ C}

noncomputable def heat (C : Set (Vec d)) (t : ℝ) : ℝ :=
  ∫ x in Cᶜ, hit C t x ∂(mu C)

noncomputable def weightedHeat (S : Finset (Vec d)) (T : Vec d →ₗ[ℝ] Vec d)
    (C : Set (Vec d)) (t : ℝ) : ℝ :=
  ∫ x in Cᶜ, endpointMass (arrows S T C x) * hit C t x ∂(mu C)

theorem proposition_5_1 (S : Finset (Vec d)) (M T : Vec d →ₗ[ℝ] Vec d) (C : Set (Vec d))
    (hp : Packing S M T C) (t : ℝ) (ht : 0 < t) :
    mass S * heat C t - weightedHeat S T C t ≤
      2 * (1 - mass S) * (1 + t / 5) + t ^ 2 / 16 := by
  sorry

noncomputable def gaussianTail (z : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici z)

noncomputable def outerGain (C : Set (Vec d)) (t h b : ℝ) : ℝ :=
  ∫ y, (∫ η in (0 : ℝ)..(b * tangentRadius C y), gaussianTail ((h + η) / t)) ∂(surfaceLaw C)

noncomputable def innerGain (C : Set (Vec d)) (t h b : ℝ) : ℝ :=
  ∫ y, (∫ η in (0 : ℝ)..(min h (b * max (tangentRadius C y - h) 0)),
    gaussianTail ((h - η) / t)) ∂(surfaceLaw C)

noncomputable def densityError (t h : ℝ) : ℝ :=
  ∫ s in Set.Ioi h, gaussianTail (s / t) * (Real.exp s - 1 + s)

theorem proposition_6_1 (S : Finset (Vec d)) (M T : Vec d →ₗ[ℝ] Vec d) (C : Set (Vec d))
    (hp : Packing S M T C) (hrho : 1999 / 2000 ≤ mass S)
    (t h : ℝ) (ht : 0 < t) (hh : 0 < h) :
    mass S * heat C t - weightedHeat S T C t ≥
      (∫ f in (1 / 2 : ℝ)..(mass S), outerGain C t h (beta f) + innerGain C t h (beta f)) -
        densityError t h := by
  sorry

end PalomarQ20
