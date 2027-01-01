module

public import Gap.Angular.PointwiseProjectedScore
public import Gap.Moving.ActualPrimitiveTime

@[expose] public noncomputable section

open MeasureTheory Set Filter TensorProduct
open scoped ContDiff TensorProduct Topology

namespace YauGap.Moving

open YauGap.Heat

/-- The fixed base point realization of the paper's map into bivectors. -/
def sphereBivectorCLM (n : ℕ) (x : Amb n) : Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n :=
  let y := (Real.sqrt (n:ℝ))⁻¹ • x
  (Real.sqrt 2)⁻¹ • ((TensorProduct.mkL ℝ (Amb n) (Amb n)) y -
    (TensorProduct.mkL ℝ (Amb n) (Amb n)).flip y)

@[simp] theorem sphereBivectorCLM_apply (n : ℕ) (x u : Amb n) :
    sphereBivectorCLM n x u = sphereBivector n x u := rfl

theorem sphereBivectorCLM_continuous (n : ℕ) : Continuous (sphereBivectorCLM n) := by
  let f := fun x : Amb n => (Real.sqrt (n:ℝ))⁻¹ • x
  have hf : Continuous f := (continuous_const (y := (Real.sqrt (n:ℝ))⁻¹)).smul
    (continuous_id : Continuous (id : Amb n → Amb n))
  exact (((TensorProduct.mkL ℝ (Amb n) (Amb n)).continuous.comp hf).sub
    ((TensorProduct.mkL ℝ (Amb n) (Amb n)).flip.continuous.comp hf)).const_smul ((Real.sqrt 2)⁻¹ : ℝ)

/-- The moving bivector derivative keeps the same sampled line at every
time, and differentiates the actual scale primitive's tangent integral. -/
theorem moving_primitive_bivector_hasDerivAt {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (e : Amb n ⊗[ℝ] Amb n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let L := (lineComplement e).comp (sphereBivectorCLM n x)
    HasDerivAt (fun l => L (scalePrimitiveGradient v l x)) (t⁻¹ • L (gradS (v t) x)) t := by
  let L := (lineComplement e).comp (sphereBivectorCLM n x)
  have h := (actual_primitive_gradient_hasDerivAt hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).2
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  have hd := L.hasFDerivAt.comp_hasDerivAt t h
  rw [L.map_smul] at hd
  change HasDerivAt (fun l => L (scalePrimitiveGradient v l x)) (t⁻¹ • L (gradS (v t) x)) t
  exact hd

end YauGap.Moving
