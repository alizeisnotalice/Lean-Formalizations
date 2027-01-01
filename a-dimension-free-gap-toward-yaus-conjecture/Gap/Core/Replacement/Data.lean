module
public import Gap.Core.Entropy.Hypercontractivity
public import Gap.Selection.HeatReplacementBudget

/-! # Analytic bounds for finite heat densities with bounded first variation -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Replacement
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Entropy
variable {n : ℕ} {p : ℝ → Amb n → ℝ} {φ : Amb n → ℝ} {x : Amb n} {K t : ℝ}

def PositiveJoint (u : ℝ → Amb n → ℝ) : Prop :=
  ContinuousOn (fun z : ℝ × Amb n => u z.1 z.2) (Ioi 0 ×ˢ shell n)

structure Bounds (p : ℝ → Amb n → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  smooth : ∀ t > 0, ContDiff ℝ ∞ (p t)
  positive : ∀ t > 0, ∀ z, ‖z‖ = Real.sqrt n → 0 < p t z
  joint : PositiveJoint p
  lapJoint : PositiveJoint (fun t => lapS (p t))
  deriv : ∀ t > 0, ∀ z, ‖z‖ = Real.sqrt n →
    HasDerivAt (fun r => p r z) (lapS (p t) z) t
  mass : ∀ t > 0, (∫ z, p t z ∂round n) = ∫ z, p 1 z ∂round n
  mass_le : (∫ z, p 1 z ∂round n) ≤ K
  budget : ∀ t > 0, t ≤ 1 →
    (∫ z, ‖gradS (p t) z‖^2 / p t z ∂round n) ≤ K/t ∧
    ∃ G : Amb n → ℝ, Integrable G (round n) ∧ (∀ᵐ z ∂round n, 0 ≤ G z) ∧
      (∫ z, G z ∂round n) ≤ K / Real.sqrt t ∧
      ∀ᵐ z ∂round n, ‖gradS (p t) z‖^2 / p t z - p t z/(2*t) - G z ≤ lapS (p t) z

theorem Bounds.total (h : Bounds p K) (ht : 0 < t) : (∫ z, p t z ∂round n) ≤ K :=
  (h.mass t ht).trans_le h.mass_le

theorem Bounds.floor (h : Bounds p K) (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ shell n, a < p t z :=
  positive_floor (h.smooth t ht).continuous (h.positive t ht)

end YauGap.Replacement
