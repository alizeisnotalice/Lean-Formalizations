module
public import Gap.Angular.ComplexAngularIdentity

/-! # Lemma 6.3 for real charges and real Hermitian pairings -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Paper
open YauGap.Geometry YauGap.Selection YauGap.Endpoint

def primitiveRep {n : ℕ} (hn : 0 < n) (ρ G u : Amb n → ℝ) (t : ℝ) (x : Amb n) :=
  u x - scalarRotationHeat hn (Real.toNNReal t) u x + t * (∫ y,G y ∂weighted ρ)

def AngularIdentity {n : ℕ} (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (G u : Amb n → ℝ) (C : ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ (∫ x, u x ∂round n) = 0 ∧
  (∀ x, ‖x‖ = Real.sqrt n → -lapS u x = ρ x*G x - (∫ y,G y ∂weighted ρ)) ∧
  Real.sqrt (∫ x, ‖gradS u x‖^2 ∂round n) ≤ C*Real.sqrt (massSq (weighted ρ) G) ∧
  ∀ t : ℝ, 0 < t →
    let J := primitiveRep hn ρ G u t
    (∀ x, ‖x‖ = Real.sqrt n → J x = roundHeatPrimitive n t (fun y => ρ y*G y) x) ∧
    chargeAngularAt hn (Real.toNNReal t) ρ A G =
      normalDefect ρ A G +
        (chargeCorrectedPair hn 0 ρ A G u - chargeCorrectedPair hn (Real.toNNReal t) ρ A G u) -
        2 * mixedEnergy (weighted ρ) A G J +
        (∫ x, G x * roundHeatPrimitive n t (fun y => ρ y*G y) x ∂weighted ρ) -
        t * (∫ x, G x ∂weighted ρ)^2

theorem lemma_6_3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ hn : 2 ≤ n,
    ∀ (ρ : Amb n → ℝ) (A : Amb n → End n), SmoothPair ρ A →
    ∀ G : Amb n → ℝ, ContDiff ℝ ∞ G → ∃ u, AngularIdentity (by omega : 0 < n) ρ A G u C := by
  obtain ⟨C,hC,hB⟩ := charge_potential_gradient_bound
  refine ⟨C,hC,?_⟩
  intro n hn ρ A h G hG
  obtain ⟨u,hu,hm,he,ht⟩ := lemma63_angular_energy (by omega : 0 < n) h hG
  refine ⟨u,hu,hm,he,hB n hn ρ A h u G hu hG hm ?_,ht⟩
  intro x hx
  linarith only [he x hx]

end YauGap.Paper
