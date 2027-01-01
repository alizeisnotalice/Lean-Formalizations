module

public import Gap.Moving.HeatObstacleMajorant
public import Gap.Moving.HeatObstacle

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace Set
open scoped InnerProductSpace ContDiff Topology

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- On the active set the same heat-defined Bellman solution from (7.1)
has the required upper bound for its true stress operator. -/
theorem heat_obstacle_active_L_le (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b : ℝ} (hε : 0 < ε) (hb : 0 ≤ b) {l : ℝ} (hl : 0 ≤ l) (hlU : l ≤ ε^2/32)
    (u q : RoundDomain n)
    (hu : ∀ᵐ x ∂weighted ρ, max
      (obstacleY p h ε u x - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) x)
      (obstacleZ p h s ε u x - obstacleZ p h s ε q x) = 0) :
    ∀ᵐ x ∂weighted ρ, b < weightedH2Value p u x →
      weightedH2L p A h.2.1.continuous u x ≤
        (Real.exp 2 / ε) * weightedH2Value p
          (intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| l) x := by
  let L := weightedH2L p A h.2.1.continuous
  let V := weightedH2Value p
  let f := V (intrinsicHeatAverageGraph hn p h (ε^2) q)
  let G := V (intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |V q| l)
  have hF : |f| ≤ Real.exp 2 • G := by
    dsimp only [f, G, V]
    rw [value_intrinsicHeatAverageGraph]
    exact obstacleForcing_le_auxiliary hn p h (pow_pos hε 2) (V q) hl hlU
  have hG := (Lp.coeFn_le _ _).mpr ((le_abs_self f).trans hF)
  have hy : obstacleY p h ε u = V u + ε • L u := rfl
  filter_upwards [hu, hG, Lp.coeFn_smul (Real.exp 2) G, Lp.coeFn_add (V u) (ε • L u),
    Lp.coeFn_smul ε (L u)] with x hux hg hgs hs₁ hs₂ hx
  have hL : obstacleY p h ε u x - f x ≤ 0 := (le_max_left _ _).trans_eq hux
  rw [hy, hs₁] at hL
  change V u x + (ε • L u) x - f x ≤ 0 at hL
  rw [hs₂] at hL
  change V u x + ε * L u x - f x ≤ 0 at hL
  rw [hgs] at hg
  change f x ≤ Real.exp 2 * G x at hg
  change L u x ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hε, mul_comm (L u x)]
  linarith only [hL, hg, hx, hb]

/-- Quartic absorption with the exact time powers from (7.5). -/
theorem quartic_heat_absorption {z d l c : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hl : 0 < l) (hc : 0 ≤ c) :
    4 * z^3 * (c*d) ≤ z^4 / (8*l) + (4*32^3*c^4) * l^3*d^4 := by
  by_cases h : 32*l*(c*d) ≤ z
  · have hfirst : 4 * z^3 * (c*d) ≤ z^4 / (8*l) := by
      rw [le_div_iff₀ (by positivity : 0 < 8*l)]
      have he := mul_le_mul_of_nonneg_right h (pow_nonneg hz 3)
      nlinarith only [he]
    exact hfirst.trans (le_add_of_nonneg_right (by positivity))
  · have hp := pow_le_pow_left₀ hz (le_of_not_ge h) 3
    have he := mul_le_mul_of_nonneg_right hp (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (mul_nonneg hc hd))
    have hfirst : 4 * z^3 * (c*d) ≤ (4*32^3*c^4) * l^3*d^4 := by nlinarith only [he]
    exact hfirst.trans (le_add_of_nonneg_left (by positivity))

/-- The first-derivative expression for the quartic obstacle weight on the
round graph. -/
def obstacleWeightedGrad (b : ℝ) (p : RoundDensityBounds ρ) (u : RoundDomain n)
    (x : Amb n) : Amb n :=
  (4 * (max (weightedH2Value p u x - b) 0)^3) • (YauGap.Selection.roundH2Gradient (n := n)) u x

/-- The second-order stress expression for the quartic obstacle weight.
Its weak identification requires a chain rule on the round graph. -/
def obstacleStressExpression (b : ℝ) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (x : Amb n) : ℝ :=
  let z := max (weightedH2Value p u x - b) 0
  4 * z^3 * weightedH2L p A h.2.1.continuous u x -
    12 * z^2 * ⟪A x ((YauGap.Selection.roundH2Gradient (n := n)) u x), (YauGap.Selection.roundH2Gradient (n := n)) u x⟫_ℝ

theorem obstacleWeightedGrad_score (b : ℝ) (p : RoundDensityBounds ρ) (u : RoundDomain n)
    (x : Amb n) :
    ⟪A x (obstacleWeightedGrad b p u x), obstacleWeightedGrad b p u x⟫_ℝ /
      obstacleWeight b (weightedH2Value p u) x =
        16 * (max (weightedH2Value p u x - b) 0)^2 *
          ⟪A x ((YauGap.Selection.roundH2Gradient (n := n)) u x), (YauGap.Selection.roundH2Gradient (n := n)) u x⟫_ℝ := by
  let z := max (weightedH2Value p u x - b) 0
  simp only [obstacleWeightedGrad, obstacleWeight, map_smul, real_inner_smul_left, real_inner_smul_right]
  change (4*z^3 * (4*z^3 * _)) / z^4 = _
  change (4*z^3 * (4*z^3 * _)) / z^4 = 16*z^2 * _
  by_cases h : z = 0
  · simp [h]
  · field_simp
    ring

theorem obstacle_stress_expression_upper (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b : ℝ} (hε : 0 < ε) (hb : 0 ≤ b) {l : ℝ}
    (hl : 0 < l) (hlU : l ≤ ε^2/32) (u q : RoundDomain n)
    (hu : ∀ᵐ x ∂weighted ρ, max
      (obstacleY p h ε u x - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) x)
      (obstacleZ p h s ε u x - obstacleZ p h s ε q x) = 0) :
    let G := weightedH2Value p (intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| l)
    let W := obstacleWeight b (weightedH2Value p u)
    ∀ᵐ x ∂weighted ρ, obstacleStressExpression b p h u x ≤
      W x / (8*l) + (4*32^3*(Real.exp 2 / ε)^4) * l^3 * (G x)^4 -
        (3/4) * (⟪A x (obstacleWeightedGrad b p u x), obstacleWeightedGrad b p u x⟫_ℝ / W x) := by
  dsimp only
  let G := weightedH2Value p (intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| l)
  have hG : 0 ≤ G := intrinsicAuxiliaryGraph_nonneg hn p h (pow_pos hε 2) (abs_nonneg _) l
  filter_upwards [heat_obstacle_active_L_le hn p h hε hb hl.le hlU u q hu,
    (Lp.coeFn_nonneg G).mpr hG] with x hx hGx
  rw [obstacleWeightedGrad_score]
  by_cases hactive : b < weightedH2Value p u x
  · have he := mul_le_mul_of_nonneg_left (hx hactive)
      (show 0 ≤ 4 * (max (weightedH2Value p u x-b) 0)^3 by positivity)
    have hf := quartic_heat_absorption (le_max_right (weightedH2Value p u x-b) 0) hGx hl
      (div_nonneg (Real.exp_pos 2).le hε.le)
    unfold obstacleStressExpression obstacleWeight
    change _ ≤ _ + (4*32^3*(Real.exp 2 / ε)^4) * l^3 * (G x)^4 - _
    nlinarith only [he,hf]
  · have hz : max (weightedH2Value p u x-b) 0 = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hactive))
    simp only [obstacleStressExpression, obstacleWeight, hz, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_pow (by decide : (3 : ℕ) ≠ 0), zero_pow (by decide : (4 : ℕ) ≠ 0),
      mul_zero, zero_mul, zero_div, zero_add, sub_zero]
    positivity

end YauGap.Moving
