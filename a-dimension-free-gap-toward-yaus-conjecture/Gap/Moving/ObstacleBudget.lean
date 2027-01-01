module

public import Gap.Moving.ObstacleComparison

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

open YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem obstacle_solution_below (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε)
    {f : Lp ℝ 2 (weighted ρ)} {u q : RoundDomain n}
    (hu : ∀ᵐ x ∂weighted ρ,
      max (obstacleY p h ε u x - f x) (obstacleZ p h s ε u x - obstacleZ p h s ε q x) = 0) :
    ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ weightedH2Value p q x := by
  let Z := obstacleZ p h s ε
  have he : ∀ᵐ x ∂weighted ρ, Z (u - q) x ≤ 0 := by
    rw [map_sub]
    filter_upwards [hu, Lp.coeFn_sub (Z u) (Z q)] with x hx hsub
    rw [hsub]
    change Z u x - Z q x ≤ 0
    exact (le_max_right _ _).trans_eq hx
  have hle := obstacleZ_nonpos_implies_value_nonpos hn p h hs hε he
  rw [map_sub] at hle
  filter_upwards [hle, Lp.coeFn_sub (weightedH2Value p u) (weightedH2Value p q)] with x hx hsub
  rw [hsub] at hx
  exact sub_nonpos.mp hx

private theorem obstacle_residuals_orthogonal (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε : ℝ} {f : Lp ℝ 2 (weighted ρ)} {u q : RoundDomain n}
    (hu : ∀ᵐ x ∂weighted ρ,
      max (obstacleY p h ε u x - f x) (obstacleZ p h s ε u x - obstacleZ p h s ε q x) = 0) :
    ⟪obstacleY p h ε u - f, obstacleZ p h s ε (u - q)⟫_ℝ = 0 := by
  let Y := obstacleY p h ε
  let Z := obstacleZ p h s ε
  change ⟪Y u - f, Z (u - q)⟫_ℝ = 0
  rw [map_sub, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu, Lp.coeFn_sub (Y u) f, Lp.coeFn_sub (Z u) (Z q)] with x hx hy hz
  change (Z u - Z q) x * (Y u - f) x = 0
  rw [hy, hz]
  change (Z u x - Z q x) * (Y u x - f x) = 0
  rcases le_total (Z u x - Z q x) (Y u x - f x) with hle | hle
  · rw [max_eq_left hle] at hx
    rw [hx, mul_zero]
  · rw [max_eq_right hle] at hx
    rw [hx, zero_mul]

/-- The exact energy identity from multiplication of the two residuals. -/
theorem obstacle_energy_identity (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε : ℝ} {f : Lp ℝ 2 (weighted ρ)} {u q : RoundDomain n}
    (hu : ∀ᵐ x ∂weighted ρ,
      max (obstacleY p h ε u x - f x) (obstacleZ p h s ε u x - obstacleZ p h s ε q x) = 0) :
    let V := weightedH2Value p
    let L := weightedH2L p A h.2.1.continuous
    let X := weightedH2X p h.1.continuous s
    let Z := obstacleZ p h s ε
    let e := u - q
    ⟪V e, Z e⟫_ℝ + ε * ⟪L u, V u⟫_ℝ + ε^2 * ⟪L u, X u⟫_ℝ =
      ε * ⟪L u, Z q⟫_ℝ + ⟪f - V q, Z e⟫_ℝ := by
  dsimp only
  let Y := obstacleY p h ε
  let Z := obstacleZ p h s ε
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let e := u - q
  change ⟪V e, Z e⟫_ℝ + ε * ⟪L u, V u⟫_ℝ + ε^2 * ⟪L u, X u⟫_ℝ =
    ε * ⟪L u, Z q⟫_ℝ + ⟪f - V q, Z e⟫_ℝ
  have horth : ⟪Y u - f, Z e⟫_ℝ = 0 := obstacle_residuals_orthogonal p h hu
  have hY : Y u - f = V e + ε • L u - (f - V q) := by
    change V u + ε • L u - f = V (u - q) + ε • L u - (f - V q)
    rw [map_sub]
    abel
  have hZ : ⟪L u, Z e⟫_ℝ = ⟪L u, V u⟫_ℝ + ε * ⟪L u, X u⟫_ℝ - ⟪L u, Z q⟫_ℝ := by
    change ⟪L u, Z (u - q)⟫_ℝ = _
    rw [map_sub, inner_sub_right]
    change ⟪L u, V u + ε • X u⟫_ℝ - _ = _
    rw [inner_add_right, real_inner_smul_right]
  rw [hY, inner_sub_left, inner_add_left, real_inner_smul_left, hZ] at horth
  nlinarith only [horth]

private theorem le_young_of_sq {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : x^2 ≤ A * B) :
    x ≤ (A + B) / 2 := by
  by_cases hx : x ≤ 0
  · exact hx.trans (by positivity)
  · apply (sq_le_sq₀ (le_of_not_ge hx) (by positivity)).mp
    nlinarith only [h, sq_nonneg (A - B)]

/-- Quantitative obstacle bound once the two independent forcing and charge
pairing estimates are supplied. Their constants are visible in the bound. -/
theorem obstacle_energy_of_pairing_bounds (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε K C : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    {f : Lp ℝ 2 (weighted ρ)} {u q : RoundDomain n}
    (hu : ∀ᵐ x ∂weighted ρ,
      max (obstacleY p h ε u x - f x) (obstacleZ p h s ε u x - obstacleZ p h s ε q x) = 0)
    (hcharge : ⟪weightedH2L p A h.2.1.continuous u, obstacleZ p h s ε q⟫_ℝ^2 ≤
      4 * K * ⟪weightedH2L p A h.2.1.continuous u, weightedH2Value p u⟫_ℝ)
    (hforcing : ⟪f - weightedH2Value p q, obstacleZ p h s ε (u - q)⟫_ℝ^2 ≤
      C * ε^2 * K * ⟪weightedH2Value p (u - q), obstacleZ p h s ε (u - q)⟫_ℝ) :
    let V := weightedH2Value p
    let L := weightedH2L p A h.2.1.continuous
    let X := weightedH2X p h.1.continuous s
    let Z := obstacleZ p h s ε
    let e := u - q
    ⟪V e, Z e⟫_ℝ + ε * ⟪L u, V u⟫_ℝ + ε^2 * ⟪L u, X u⟫_ℝ ≤ (4 + C) * ε * K := by
  dsimp only
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let Z := obstacleZ p h s ε
  let e := u - q
  let a := ⟪V e, Z e⟫_ℝ
  let b := ⟪L u, V u⟫_ℝ
  let d := ⟪L u, X u⟫_ℝ
  let g₁ := ⟪L u, Z q⟫_ℝ
  let g₂ := ⟪f - V q, Z e⟫_ℝ
  have hb : 0 ≤ b := by
    rw [show b = ⟪V u, L u⟫_ℝ from real_inner_comm _ _]
    exact (weighted_value_pair_nonneg hn p h hs.le u).1
  have ha : 0 ≤ a := by
    change 0 ≤ ⟪V e, V e + ε • X e⟫_ℝ
    rw [inner_add_right, real_inner_smul_right]
    exact add_nonneg real_inner_self_nonneg
      (mul_nonneg hε.le (weighted_value_pair_nonneg hn p h hs.le e).2)
  have hd : 0 ≤ d := by
    obtain ⟨c, hc, hCoerce⟩ := weighted_cross_coercive hn p h hs
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hCoerce u)
  have h₁ : g₁ ≤ (b + 4 * K) / 2 := by
    apply le_young_of_sq hb (by positivity)
    rw [mul_comm b (4 * K)]
    exact hcharge
  have h₂ : g₂ ≤ (a + C * ε^2 * K) / 2 := by
    apply le_young_of_sq ha (by positivity)
    rw [mul_comm a (C * ε^2 * K)]
    exact hforcing
  have heq : a + ε * b + ε^2 * d = ε * g₁ + g₂ := obstacle_energy_identity p h hu
  have h₁' := mul_le_mul_of_nonneg_left h₁ hε.le
  have h₂' := mul_le_mul_of_nonneg_left hε₁ (mul_nonneg hC (mul_nonneg hε.le hK))
  change a + ε * b + ε^2 * d ≤ _
  nlinarith only [heq, h₁', h₂, h₂', mul_nonneg (sq_nonneg ε) hd]

end YauGap.Moving
