module
public import Gap.Core.ClassicalKilling

/-! # Lemma 6.2. Killing decomposition and projected normal score -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff TensorProduct
namespace YauGap.Paper
open YauGap.Heat

/-- The distributional derivative is tested on the actual heat kernel.
For every C¹ scalar it agrees with the ordinary integral of the gradient.
The fixed line is arbitrary and does not depend on the sampled normal. -/
theorem lemma_6_2 {n : ℕ} (hn : 2 ≤ n) {ρ F : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {v : ℝ} (hv : 0 < v) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hF : Continuous F) :
    sphereBivector n x (gradS (stressedHeat n (weighted ρ) F v) x) =
      weakTangentHeat n (weighted ρ) A F v x + normalScoreVector n (weighted ρ) A F v x ∧
    (ContDiff ℝ 1 F → sphereBivector n x (gradS (stressedHeat n (weighted ρ) F v) x) =
      (∫ y, kernel n v x y • sphereBivector n y (A y (gradS F y)) ∂weighted ρ) +
        normalScoreVector n (weighted ρ) A F v x) ∧
    ∀ e : Amb n ⊗[ℝ] Amb n, ‖e‖ = 1 →
      ‖lineComplement e (normalScoreVector n (weighted ρ) A F v x)‖ ^ 2 ≤
        angularError n (weighted ρ) A F e v x *
          (deriv (Heat.heatMass n (weighted ρ) x) v + Heat.heatMass n (weighted ρ) x v / (2*v)) := by
  have hn' : 0 < n := by omega
  have hw := weak_decomposition hn' h hv hF x
  refine ⟨hw,?_,fun _ he => projected_normalScore hn' h hv hx hF he⟩
  intro hc
  rw [hw,tangent_heat_classical hn' h hv hc]

end YauGap.Paper
