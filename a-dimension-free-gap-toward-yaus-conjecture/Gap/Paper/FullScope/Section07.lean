module
public import Gap.Moving.Proposition7_1

@[expose] public noncomputable section

namespace YauGap.Moving
section
open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal Topology
open YauGap.Heat YauGap.Comparison YauGap.Geometry YauGap.Selection YauGap.Endpoint

/- Original numbered environment 7.1: single_weight_uniform_moving; actual original source declaration YauGap.Moving.proposition_7_1. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_7_1_single_weight_uniform_moving {ε b M c C : ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hb : 0 < b) (hM : 0 ≤ M) (hc : 0 < c) (hcc : c ≤ C) :
    ∃ T₀ L₃ L₄ : ℝ, 0 < T₀ ∧ 0 < L₃ ∧ 0 < L₄ ∧
      ∀ {n : ℕ} (hn₂ : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
        (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A) {s K : ℝ} (hs : s ∈ Ioc 0 1)
        (q qX y : RoundDomain n)
        (hqY : weightedH2Value p q = weightedH2X p pair.1.continuous s y)
        (hqX : weightedH2Value p qX = weightedH2X p pair.1.continuous s q)
        (hqBound : ∀ᵐ x ∂weighted ρ, |weightedH2Value p q x|+|weightedH2Value p qX x| ≤ M)
        (hK : singleWeightEnergy p pair s q qX y ≤ K),
      let hn : 0 < n := by omega
      let V := weightedH2Value p
      let L := weightedH2L p A pair.2.1.continuous
      let X := weightedH2X p pair.1.continuous s
      ∃ u : RoundDomain n,
        (∀ᵐ x ∂weighted ρ, max
          (obstacleY p pair ε u x-V (intrinsicHeatAverageGraph hn p pair (ε^2) q) x)
          (obstacleZ p pair s ε u x-obstacleZ p pair s ε q x) = 0) ∧
        (∀ᵐ x ∂weighted ρ, V u x ≤ V q x) ∧
        (‖V (q-u)‖^2+ε*s*‖(q-u).val.2.1‖^2+ε*⟪L u,V u⟫_ℝ+ε^2*⟪L u,X u⟫_ℝ ≤ 9*ε*K) ∧
        (V q ≠ 0 →
          let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
          let σ := obstacleMeasure (weighted ρ) b (V u)
          ∀ T ∈ Ioc 0 T₀,
          (∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
            (0 < v t x ∧ -48 ≤ t*deriv (fun l => Real.log (v l x)) t ∧
              t*deriv (fun l => Real.log (v l x)) t ≤ 96 ∧
              ‖gradS (Real.log ∘ v t) x‖ ≤ 68/Real.sqrt t ∧ |lapS (Real.log ∘ v t) x| ≤ 9360/t) ∧
            (v t x ≤ scaleCeiling s t/(2^52:ℝ) →
              (1/4:ℝ) ≤ t*deriv (fun l => Real.log (v l x)) t ∧
              v t x/96 ≤ scalePrimitive v t x ∧ scalePrimitive v t x ≤ 4*v t x)) ∧
          (∀ x, ‖x‖ = Real.sqrt n →
            volume {w : ℝ | Real.exp w ≤ T ∧ x ∈ centralBand c C s v (Real.exp w)} ≤
              ENNReal.ofReal (8*Real.log (C/c)+Real.log ((2^52:ℝ)*C/c)/48)) ∧
          (∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
            scalePrimitive v t x/s ∈ Icc c C → v t x/s ∈ Icc (c/4) (96*C)) ∧
          (∃ W : Amb n → ℝ, Charge W ∧ W =ᵐ[weighted ρ] obstacleWeight b (V u) ∧
            raw (ρ*W) = σ ∧ singleWeightW3 (ρ := ρ) (A := A) hn W σ v s c C T ≤ ENNReal.ofReal (L₃*s*K)) ∧
          ∃ a : ℝ × Amb n → ℝ, Measurable a ∧
            (∀ α x, 0 < a (α,x) →
              α ∈ Icc (1:ℝ) 2 ∧ ‖x‖ = Real.sqrt n ∧ a (α,x) ∈ Ioc 0 T ∧ v (a (α,x)) x = α*s) ∧
            (∀ α ∈ Icc (1:ℝ) 2, ∀ x, ‖x‖ = Real.sqrt n →
              ∀ t ∈ Ioc 0 T, v t x = α*s → a (α,x) = t) ∧
            (∀ α ∈ Icc (1:ℝ) 2, ∀ x, ‖x‖ = Real.sqrt n →
              ∀ t ∈ Ioc 0 T, v t x = α*s →
                ∃ f : Amb n → ℝ, f x = t ∧ DifferentiableAt ℝ f x ∧
                  (∀ᶠ z in 𝓝 x, v (f z) z = α*s) ∧
                  (∀ᶠ z in 𝓝 x, ‖z‖ = Real.sqrt n → f z ∈ Ioc 0 T → a (α,z) = f z) ∧
                  ‖gradS (Real.sqrt ∘ f) x‖ ≤ 136 ∧
                  centralCrossingCost A v a (α,x) = ENNReal.ofReal
                    ⟪A x (gradS (Real.log ∘ Real.sqrt ∘ f) x),gradS (Real.log ∘ Real.sqrt ∘ f) x⟫_ℝ) ∧
            (∫⁻ α in Icc (1:ℝ) 2,∫⁻ x,centralCrossingCost A v a (α,x) ∂σ) ≤ ENNReal.ofReal (L₄*K)) := by
  first
  | exact YauGap.Moving.proposition_7_1
  | apply YauGap.Moving.proposition_7_1 <;> assumption
end
end YauGap.Moving

