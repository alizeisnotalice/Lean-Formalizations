module
public import Gap.Paper.Score
@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff TensorProduct
namespace YauGap.Paper
open YauGap.Heat

/-- Lemma 6.2 in its distributional sense, as specified in the proof in
the manuscript. Mere differentiability does not guarantee absolute
integrability of the pointwise derivative. The classical integral
identity is retained when its C¹ hypothesis provides that integrability. -/
theorem lemma_6_2_differentiable_distributional {n : ℕ} (hn : 2 ≤ n) {ρ F : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {v : ℝ} (hv : 0 < v) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hF : Differentiable ℝ F) :
    sphereBivector n x (gradS (stressedHeat n (weighted ρ) F v) x) =
      weakTangentHeat n (weighted ρ) A F v x + normalScoreVector n (weighted ρ) A F v x ∧
    ∀ e : Amb n ⊗[ℝ] Amb n, ‖e‖ = 1 →
      ‖lineComplement e (normalScoreVector n (weighted ρ) A F v x)‖ ^ 2 ≤
        angularError n (weighted ρ) A F e v x *
          (deriv (Heat.heatMass n (weighted ρ) x) v + Heat.heatMass n (weighted ρ) x v / (2*v)) :=
  ⟨(lemma_6_2 hn h hv hx hF.continuous).1,(lemma_6_2 hn h hv hx hF.continuous).2.2⟩
end YauGap.Paper
