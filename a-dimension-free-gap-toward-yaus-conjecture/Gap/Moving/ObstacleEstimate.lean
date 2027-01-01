module

public import Gap.Moving.ObstacleBudget
public import Gap.Moving.WeightedGraphIdentities

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The obstacle estimate (7.1) on the actual graph, conditional on the
two forcing and charge pairing bounds. These estimates are separate from
the Bellman existence and order arguments. -/
theorem exists_obstacle_estimate_of_pairing_bounds
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε K C : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (f : Lp ℝ 2 (weighted ρ)) (q : RoundDomain n)
    (hcharge : ∀ u : RoundDomain n,
      ⟪weightedH2L p A h.2.1.continuous u, obstacleZ p h s ε q⟫_ℝ^2 ≤
        4 * K * ⟪weightedH2L p A h.2.1.continuous u, weightedH2Value p u⟫_ℝ)
    (hforcing : ∀ e : RoundDomain n,
      ⟪f - weightedH2Value p q, obstacleZ p h s ε e⟫_ℝ^2 ≤
        C * ε^2 * K * ⟪weightedH2Value p e, obstacleZ p h s ε e⟫_ℝ) :
    ∃ u : RoundDomain n,
      (∀ᵐ x ∂weighted ρ,
        max (obstacleY p h ε u x - f x) (obstacleZ p h s ε u x - obstacleZ p h s ε q x) = 0) ∧
      (∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ weightedH2Value p q x) ∧
      ‖weightedH2Value p (q - u)‖ ^ 2 + ε * s * ‖(q - u).val.2.1‖ ^ 2 +
        ε * ⟪weightedH2L p A h.2.1.continuous u, weightedH2Value p u⟫_ℝ +
        ε^2 * ⟪weightedH2L p A h.2.1.continuous u, weightedH2X p h.1.continuous s u⟫_ℝ ≤
          (4 + C) * ε * K := by
  obtain ⟨u, hu, _⟩ := existsUnique_roundObstacle hn p h hs hε f q
  refine ⟨u, hu, obstacle_solution_below hn p h hs.le hε.le hu, ?_⟩
  have hB := obstacle_energy_of_pairing_bounds hn p h hs hε hε₁ hK hC hu (hcharge u) (hforcing (u-q))
  dsimp only at hB
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let e := u-q
  have he : ⟪V e, obstacleZ p h s ε e⟫_ℝ =
      ‖V (q-u)‖^2 + ε * s * ‖(q-u).val.2.1‖^2 := by
    change ⟪V e, V e + ε • X e⟫_ℝ = _
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, weighted_value_X_eq hn p h s e]
    have heq : q - u = -e := (neg_sub u q).symm
    rw [heq, map_neg, norm_neg]
    change ‖V e‖ ^ 2 + ε * (s * ‖e.val.2.1‖^2) = ‖V e‖ ^ 2 + ε * s * ‖-e.val.2.1‖^2
    rw [norm_neg, mul_assoc]
  change ⟪V e, obstacleZ p h s ε e⟫_ℝ + ε * ⟪L u, V u⟫_ℝ + ε^2 * ⟪L u, X u⟫_ℝ ≤ _ at hB
  rwa [he] at hB

end YauGap.Moving
