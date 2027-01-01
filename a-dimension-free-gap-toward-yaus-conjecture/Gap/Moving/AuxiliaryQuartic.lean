module

public import Gap.Moving.WeakObstacleSource

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def auxiliaryQuartic (C t : ℝ) (p : RoundDensityBounds ρ) (u : RoundDomain n)
    (x : Amb n) : ℝ :=
  C * t^4 * obstacleWeight 0 (weightedH2Value p u) x

def auxiliaryQuartic_L (C t : ℝ) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (x : Amb n) : ℝ :=
  C * t^4 * obstacleStressExpression 0 p h u x

def auxiliaryQuartic_E (C t : ℝ) (p : RoundDensityBounds ρ)
    (A : Amb n → End n) (u : RoundDomain n) (x : Amb n) : ℝ :=
  C * t^4 * (⟪A x (obstacleWeightedGrad 0 p u x), obstacleWeightedGrad 0 p u x⟫_ℝ /
    obstacleWeight 0 (weightedH2Value p u) x)

/-- The derivative expression for the actual correction, as an L¹ class. -/
def auxiliaryQuartic_dot (C t : ℝ) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (x : Amb n) : ℝ :=
  4/t * auxiliaryQuartic C t p u x +
    8*(C*t^4) * posPow 3 (weightedH2Value p u x) * weightedH2L p A h.2.1.continuous u x

theorem auxiliaryQuartic_weakGreen (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (C t : ℝ) (u : RoundDomain n) (B : ℝ)
    (hu : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ B) {g : Amb n → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    (∫ x, auxiliaryQuartic C t p u x * Lop A g x ∂weighted ρ) =
      ∫ x, auxiliaryQuartic_L C t p h u x * g x ∂weighted ρ := by
  unfold auxiliaryQuartic auxiliaryQuartic_L
  simp only [mul_assoc, integral_const_mul]
  rw [obstacleStressExpression_test hn p h u 0 B hu hg]

theorem auxiliaryQuartic_identity (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (C t : ℝ) (ht : 0 < t) (u : RoundDomain n) (x : Amb n) :
    auxiliaryQuartic_dot C t p h u x - auxiliaryQuartic_L C t p h u x =
      (1/2) * auxiliaryQuartic_dot C t p h u x + 2/t * auxiliaryQuartic C t p u x +
        (3/4) * auxiliaryQuartic_E C t p A u x := by
  simp only [auxiliaryQuartic_dot, auxiliaryQuartic_L, auxiliaryQuartic_E]
  rw [obstacleWeightedGrad_score]
  simp only [auxiliaryQuartic, obstacleStressExpression, obstacleWeight, sub_zero, posPow]
  field_simp
  ring

theorem auxiliaryQuartic_dot_lower (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ : ℝ} (hθ : 0 < θ) {f : Lp ℝ 2 (weighted ρ)}
    (hf : 0 ≤ f) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) :
    let u := intrinsicAuxiliaryGraph hn p h hθ f t
    ∀ᵐ x ∂weighted ρ,
      (4/t-8/θ) * auxiliaryQuartic C t p u x ≤ auxiliaryQuartic_dot C t p h u x := by
  dsimp only
  let u := intrinsicAuxiliaryGraph hn p h hθ f t
  let V := weightedH2Value p u
  let L := weightedH2L p A h.2.1.continuous u
  have he : -(θ⁻¹ • V) ≤ L := intrinsicAuxiliaryGraph_L_lower hn p h hθ hf t
  have hLp := (Lp.coeFn_le _ _).mpr he
  have hVp := (Lp.coeFn_nonneg V).mpr (intrinsicAuxiliaryGraph_nonneg hn p h hθ hf t)
  filter_upwards [hLp,hVp,Lp.coeFn_neg (θ⁻¹ • V), Lp.coeFn_smul θ⁻¹ V] with x hx hp hnX hs
  change (-(θ⁻¹ • V) : Lp ℝ 2 (weighted ρ)) x ≤ L x at hx
  rw [hnX] at hx
  change -((θ⁻¹ • V) x) ≤ L x at hx
  rw [hs] at hx
  change -(θ⁻¹ * V x) ≤ L x at hx
  change 0 ≤ V x at hp
  have hh := mul_le_mul_of_nonneg_left hx
    (show 0 ≤ 8 * (C*t^4) * (V x)^3 from by positivity)
  change (4/t-8/θ) * auxiliaryQuartic C t p u x ≤ auxiliaryQuartic_dot C t p h u x
  simp only [auxiliaryQuartic_dot, auxiliaryQuartic, obstacleWeight, sub_zero, posPow]
  change (4/t-8/θ) * (C*t^4*(max (V x) 0)^4) ≤
    4/t*(C*t^4*(max (V x) 0)^4) + 8*(C*t^4)*(max (V x) 0)^3*L x
  rw [max_eq_left hp, div_eq_mul_inv 8 θ]
  nlinarith only [hh]

end YauGap.Moving
