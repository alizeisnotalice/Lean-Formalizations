module

public import Gap.Moving.WeakObstacleSource

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace YauGap.Moving

open YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The weak volume expression for the actual quartic, in the weighted
convention (X=s\rho^{-1}(-\Delta)). -/
def obstacleVolumeExpression (b s : ℝ) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (x : Amb n) : ℝ :=
  4*posPow 3 (weightedH2Value p u x-b)*weightedH2X p h.1.continuous s u x -
    12*posPow 2 (weightedH2Value p u x-b)*(s/ρ x)*‖roundH2Gradient u x‖^2

/-- The upper Bellman obstacle gives the volume-Laplacian upper bound
where the quartic is active. -/
theorem heat_obstacle_active_X_le (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) {f : Lp ℝ 2 (weighted ρ)}
    (hq : ∀ᵐ x ∂weighted ρ, |weightedH2Value p q x| ≤ M)
    (hXq : ∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s q x| ≤ M)
    (hu : ∀ᵐ x ∂weighted ρ, max (obstacleY p h ε u x-f x)
      (obstacleZ p h s ε u x-obstacleZ p h s ε q x) = 0) :
    ∀ᵐ x ∂weighted ρ, b < weightedH2Value p u x →
      weightedH2X p h.1.continuous s u x ≤ 2*M/ε := by
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  filter_upwards [hq,hXq,hu,Lp.coeFn_add (V u) (ε • X u), Lp.coeFn_add (V q) (ε • X q),
    Lp.coeFn_smul ε (X u), Lp.coeFn_smul ε (X q)] with x hq hXq hu huv hqv huX hqX hx
  have hz : obstacleZ p h s ε u x ≤ obstacleZ p h s ε q x :=
    sub_nonpos.mp ((le_max_right _ _).trans_eq hu)
  change (V u + ε • X u) x ≤ (V q + ε • X q) x at hz
  rw [huv,hqv] at hz
  change V u x+(ε • X u) x ≤ V q x+(ε • X q) x at hz
  rw [huX,hqX] at hz
  change V u x+ε*X u x ≤ V q x+ε*X q x at hz
  have hq₁ := (le_abs_self _).trans hq
  have hXq₁ := (le_abs_self _).trans hXq
  have hA := mul_le_mul_of_nonneg_left hXq₁ hε.le
  have hB := mul_le_mul_of_nonneg_right hε₁ hM
  change b < V u x at hx
  change V q x ≤ M at hq₁
  change X q x ≤ M at hXq₁
  change X u x ≤ _
  apply (le_div_iff₀ hε).mpr
  linarith only [hz,hA,hB,hq₁,hx,hb]

/-- The weak quartic volume expression is bounded pointwise from above by
the exact three-quarter power of the obstacle weight. -/
theorem obstacle_volume_expression_upper (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) {f : Lp ℝ 2 (weighted ρ)}
    (hq : ∀ᵐ x ∂weighted ρ, |weightedH2Value p q x| ≤ M)
    (hXq : ∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s q x| ≤ M)
    (hu : ∀ᵐ x ∂weighted ρ, max (obstacleY p h ε u x-f x)
      (obstacleZ p h s ε u x-obstacleZ p h s ε q x) = 0) :
    ∀ᵐ x ∂weighted ρ, obstacleVolumeExpression b s p h u x ≤
      (8*M/ε)*(obstacleWeight b (weightedH2Value p u) x)^(3/4 : ℝ) := by
  filter_upwards [heat_obstacle_active_X_le p h hε hε₁ hb hM u q hq hXq hu,h.2.2.1.2.1]
    with x hX hx
  let a := max (weightedH2Value p u x-b) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hρ := (h.2.2.2 x hx).1
  have hQ : 0 ≤ 12*a^2*(s/ρ x)*‖roundH2Gradient u x‖^2 := by positivity
  have hP : (obstacleWeight b (weightedH2Value p u) x)^(3/4 : ℝ) = a^3 := by
    change (a^4)^(3/4 : ℝ) = a^3
    rw [← Real.rpow_natCast,← Real.rpow_mul ha]
    norm_num
  have hCube : 4*a^3*weightedH2X p h.1.continuous s u x ≤ (8*M/ε)*a^3 := by
    by_cases hh : b < weightedH2Value p u x
    · exact (mul_le_mul_of_nonneg_left (hX hh) (by positivity)).trans_eq (by ring)
    · have ha₀ : a = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hh))
      simp [ha₀]
  rw [hP]
  change 4*a^3*weightedH2X p h.1.continuous s u x - 12*a^2*(s/ρ x)*‖roundH2Gradient u x‖^2 ≤ _
  exact (sub_le_self _ hQ).trans hCube

end YauGap.Moving
