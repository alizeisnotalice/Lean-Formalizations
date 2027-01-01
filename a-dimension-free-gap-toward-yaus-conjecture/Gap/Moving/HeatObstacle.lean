module

public import Gap.Moving.IntrinsicHeatAverage

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace Set
open scoped InnerProductSpace NNReal Topology

namespace YauGap.Moving

open YauGap.Selection YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual positive-time heat average satisfies the forcing budget in
the obstacle energy estimate. -/
theorem heat_obstacle_forcing_budget (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hK : 0 ≤ K) (q : RoundDomain n)
    (hq : ⟪weightedH2L p A h.2.1.continuous q, weightedH2Value p q⟫_ℝ ≤ K)
    (hX : ‖weightedH2X p h.1.continuous s q‖^2 ≤ K) :
    let f := intrinsicHeatAverageGraph hn p h (ε^2) q
    ⟪weightedH2Value p (f - q), obstacleZ p h s ε (f - q)⟫_ℝ ≤ 5 * ε^2 * K := by
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  let f := intrinsicHeatAverageGraph hn p h (ε^2) q
  let e := f-q
  let Q := fun u : RoundDomain n => ⟪V u, X u⟫_ℝ
  have hQ : Q f ≤ Q q := intrinsicHeatAverage_X_contracts hn p h (pow_pos hε _) hs q
  have hE := intrinsicHeatAverage_displacement hn p h (pow_pos hε 2) hK q hq
  change ‖V e‖^2 ≤ 2 * ε^2 * K at hE
  have hVe : ‖V e‖ ≤ (3*ε/2) * Real.sqrt K := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hK]
    nlinarith only [hE, mul_nonneg (sq_nonneg ε) hK]
  have hXq : ‖X q‖ ≤ Real.sqrt K := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt hK]
  have hx : ⟪V e, X q⟫_ℝ ≥ -(3*ε/2)*K := by
    have hN : -⟪V e, X q⟫_ℝ ≤ ‖V e‖ * ‖X q‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    calc
      -(3*ε/2)*K = -(((3*ε/2)*Real.sqrt K) * Real.sqrt K) := by
        rw [mul_assoc ((3*ε/2)), ← pow_two, Real.sq_sqrt hK]; ring
      _ ≤ -(‖V e‖ * ‖X q‖) := neg_le_neg (mul_le_mul hVe hXq (norm_nonneg _) (by positivity))
      _ ≤ _ := by linarith only [hN]
  have hsym : ⟪V f,X q⟫_ℝ = ⟪V q,X f⟫_ℝ := by
    change ⟪weightedH2Value p f, weightedH2X p h.1.continuous s q⟫_ℝ =
      ⟪weightedH2Value p q, weightedH2X p h.1.continuous s f⟫_ℝ
    rw [weighted_graph_green hn h p s f q, weighted_graph_green hn h p s q f, real_inner_comm]
  have hQe : Q e = Q f - Q q - 2 * ⟪V e,X q⟫_ℝ := by
    dsimp only [Q, e]
    rw [map_sub, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_left, hsym]
    ring
  have hQe' : Q e ≤ 3*ε*K := by linarith only [hQe, hQ, hx]
  change ⟪V e,V e + ε • X e⟫_ℝ ≤ _
  rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  change ‖V e‖^2 + ε * Q e ≤ _
  nlinarith only [hE, mul_le_mul_of_nonneg_left hQe' hε.le]

theorem heat_obstacle_charge_budget (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : 0 ≤ K)
    (q qX : RoundDomain n)
    (hqX : weightedH2Value p qX = weightedH2X p h.1.continuous s q)
    (hq : ⟪weightedH2L p A h.2.1.continuous q, weightedH2Value p q⟫_ℝ ≤ K)
    (hq' : ⟪weightedH2L p A h.2.1.continuous qX, weightedH2Value p qX⟫_ℝ ≤ K)
    (u : RoundDomain n) :
    ⟪weightedH2L p A h.2.1.continuous u, obstacleZ p h s ε q⟫_ℝ^2 ≤
      4 * K * ⟪weightedH2L p A h.2.1.continuous u, weightedH2Value p u⟫_ℝ := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let qZ := q + ε • qX
  have hqZ : V qZ = obstacleZ p h s ε q := by
    change V (q + ε • qX) = V q + ε • weightedH2X p h.1.continuous s q
    rw [map_add, map_smul, hqX]
  have hE (w : RoundDomain n) : 0 ≤ ⟪L w, V w⟫_ℝ := by
    rw [real_inner_comm]
    exact (weighted_value_pair_nonneg hn p h hs.le w).1
  have hCS := form_cauchy_schwarz V L (weighted_graph_L_symm hn h p) hE
  have hcross : ⟪L q,V qX⟫_ℝ ≤ K := by
    have ht := (hCS q qX).trans (mul_le_mul hq hq' (hE qX) hK)
    by_contra! hc
    have hh := (sq_lt_sq₀ hK (hK.trans hc.le)).mpr hc
    nlinarith only [ht, hh]
  have hqZE : ⟪L qZ,V qZ⟫_ℝ ≤ 4 * K := by
    change ⟪L (q + ε • qX), V (q + ε • qX)⟫_ℝ ≤ _
    rw [map_add, map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      weighted_graph_L_symm hn h p qX q]
    have h₁ := mul_le_mul_of_nonneg_left hcross hε.le
    have h₂ := mul_le_mul_of_nonneg_left hq' (sq_nonneg ε)
    have h₃ := mul_le_mul_of_nonneg_right hε₁ hK
    have h₄ := mul_le_mul_of_nonneg_right hε₁ (mul_nonneg hε.le hK)
    nlinarith only [hq, h₁, h₂, h₃, h₄]
  rw [← hqZ, mul_comm (4 * K)]
  exact (hCS u qZ).trans (mul_le_mul_of_nonneg_left hqZE (hE u))

/-- (7.1) holds for the obstacle constructed with the paper's genuine heat
average, so this same weight can be used in the later moving-scale bounds. -/
theorem heat_obstacle_energy (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : 0 ≤ K)
    (q qX : RoundDomain n)
    (hqX : weightedH2Value p qX = weightedH2X p h.1.continuous s q)
    (hq : ⟪weightedH2L p A h.2.1.continuous q, weightedH2Value p q⟫_ℝ ≤ K)
    (hq' : ⟪weightedH2L p A h.2.1.continuous qX, weightedH2Value p qX⟫_ℝ ≤ K)
    (hX : ‖weightedH2X p h.1.continuous s q‖^2 ≤ K) :
    ∃ u : RoundDomain n,
      (∀ᵐ x ∂weighted ρ,
        max (obstacleY p h ε u x - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) x)
          (obstacleZ p h s ε u x - obstacleZ p h s ε q x) = 0) ∧
      (∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ weightedH2Value p q x) ∧
      ‖weightedH2Value p (q - u)‖^2 + ε * s * ‖(q - u).val.2.1‖^2 +
        ε * ⟪weightedH2L p A h.2.1.continuous u, weightedH2Value p u⟫_ℝ +
        ε^2 * ⟪weightedH2L p A h.2.1.continuous u, weightedH2X p h.1.continuous s u⟫_ℝ
          ≤ 9 * ε * K := by
  let V := weightedH2Value p
  let Z := obstacleZ p h s ε
  let v := intrinsicHeatAverageGraph hn p h (ε^2) q
  let f := V v
  have hF := heat_obstacle_forcing_budget hn p h hs hε hK q hq hX
  have hforcing (e : RoundDomain n) :
      ⟪f - V q, Z e⟫_ℝ^2 ≤ 5 * ε^2 * K * ⟪V e,Z e⟫_ℝ := by
    change ⟪V v - V q, Z e⟫_ℝ^2 ≤ _
    rw [← map_sub]
    apply (obstacleZ_cauchy_schwarz hn p h hs.le hε.le (v-q) e).trans
    apply mul_le_mul_of_nonneg_right hF
    change 0 ≤ ⟪V e, V e + ε • weightedH2X p h.1.continuous s e⟫_ℝ
    rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
      weighted_value_X_eq hn p h s e]
    positivity
  simpa only [show (4+5 : ℝ) = 9 by norm_num] using
    (exists_obstacle_estimate_of_pairing_bounds hn p h hs hε hε₁ hK
      (show (0 : ℝ) ≤ 5 by norm_num) f q
      (heat_obstacle_charge_budget hn p h hs hε hε₁ hK q qX hqX hq hq') hforcing)

end YauGap.Moving
