module

public import Gap.Moving.IntrinsicHeat
public import Gap.Moving.ObstacleEstimate
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Cauchy–Schwarz for a nonnegative symmetric form represented by two
continuous linear maps with common source. -/
theorem form_cauchy_schwarz {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V L : G →L[ℝ] H)
    (hsym : ∀ u v, ⟪L u, V v⟫_ℝ = ⟪L v, V u⟫_ℝ)
    (hpos : ∀ u, 0 ≤ ⟪L u, V u⟫_ℝ) (u v : G) :
    ⟪L u, V v⟫_ℝ^2 ≤ ⟪L u, V u⟫_ℝ * ⟪L v, V v⟫_ℝ := by
  have hpol (t : ℝ) : 0 ≤ ⟪L v, V v⟫_ℝ * (t*t) + (-2 * ⟪L u, V v⟫_ℝ) * t + ⟪L u, V u⟫_ℝ := by
    have h := hpos (u - t • v)
    rw [map_sub, map_sub, map_smul, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      hsym v u] at h
    nlinarith only [h]
  have h := discrim_le_zero hpol
  unfold discrim at h
  nlinarith only [h]

/-- The actual form of the obstacle mass operator is symmetric and
nonnegative. -/
theorem obstacleZ_cauchy_schwarz (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (u v : RoundDomain n) :
    ⟪weightedH2Value p u, obstacleZ p h s ε v⟫_ℝ^2 ≤
      ⟪weightedH2Value p u, obstacleZ p h s ε u⟫_ℝ *
        ⟪weightedH2Value p v, obstacleZ p h s ε v⟫_ℝ := by
  apply form_cauchy_schwarz (obstacleZ p h s ε) (weightedH2Value p)
  · intro a b
    change ⟪weightedH2Value p a, weightedH2Value p b + ε • weightedH2X p h.1.continuous s b⟫_ℝ =
      ⟪weightedH2Value p b, weightedH2Value p a + ε • weightedH2X p h.1.continuous s a⟫_ℝ
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      weighted_graph_green hn h p s a b, weighted_graph_green hn h p s b a]
    exact congrArg₂ (·+·) (real_inner_comm _ _) (congrArg (fun y => ε * (s*y)) (real_inner_comm _ _))
  · intro u
    change 0 ≤ ⟪weightedH2Value p u, weightedH2Value p u + ε • weightedH2X p h.1.continuous s u⟫_ℝ
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, weighted_value_X_eq hn p h s u]
    positivity

/-- Actual intrinsic resolvent smoothing, on the same weighted graph. -/
theorem exists_intrinsic_resolvent_response (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ : ℝ} (hθ : 0 < θ) (q : RoundDomain n) :
    ∃ v : RoundDomain n, weightedH2Value p v + θ • weightedH2L p A h.2.1.continuous v =
      weightedH2Value p q := by
  have hsurj := (bijective_intrinsic_shift hn p h (inv_pos.mpr hθ)).surjective
  obtain ⟨v, hv⟩ := hsurj (θ⁻¹ • weightedH2Value p q)
  refine ⟨v, ?_⟩
  have he := congrArg (θ • ·) hv
  change θ • (θ⁻¹ • weightedH2Value p v + weightedH2L p A h.2.1.continuous v) =
    θ • (θ⁻¹ • weightedH2Value p q) at he
  rwa [smul_add, smul_inv_smul₀ hθ.ne', smul_inv_smul₀ hθ.ne'] at he

/-- The two forcing bounds follow from the genuine intrinsic resolvent and
the positive mixed graph pairings. This provides an independent source for
the obstacle-energy conclusion itself. -/
theorem resolvent_forcing_budget (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hK : 0 ≤ K) (q v : RoundDomain n)
    (hEnergy : ⟪weightedH2L p A h.2.1.continuous q, weightedH2Value p q⟫_ℝ ≤ K)
    (hCharge : ‖weightedH2X p h.1.continuous s q‖^2 ≤ K)
    (hresponse : weightedH2Value p v + ε^2 • weightedH2L p A h.2.1.continuous v =
      weightedH2Value p q) :
    ⟪weightedH2Value p (v - q), obstacleZ p h s ε (v - q)⟫_ℝ ≤ 3 * ε^2 * K := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let e := q - v
  let E := fun u : RoundDomain n => ⟪L u, V u⟫_ℝ
  let Q := fun u : RoundDomain n => ⟪V u, X u⟫_ℝ
  have he : V e = ε^2 • L v := by
    change V (q - v) = _
    rw [map_sub, ← hresponse, add_sub_cancel_left]
  have hqe : q = v + e := by unfold e; abel
  have hposE (u : RoundDomain n) : 0 ≤ E u := by
    change 0 ≤ ⟪L u, V u⟫_ℝ
    rw [show ⟪L u,V u⟫_ℝ = ⟪V u,L u⟫_ℝ from real_inner_comm _ _]
    exact (weighted_value_pair_nonneg hn p h hs.le u).1
  have hposQ (u : RoundDomain n) : 0 ≤ Q u := (weighted_value_pair_nonneg hn p h hs.le u).2
  have hEid : E q = E v + E e + 2 * ε^2 * ‖L v‖^2 := by
    conv_lhs => rw [hqe]
    unfold E
    rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right,
      weighted_graph_L_symm hn h p e v, he, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hL : ε^2 * ‖L v‖^2 ≤ K := by
    linarith only [hEid, hEnergy, hposE v, hposE e, mul_nonneg (sq_nonneg ε) (sq_nonneg ‖L v‖)]
  have hVE : ‖V e‖^2 ≤ ε^2 * K := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε), mul_pow, pow_two (ε^2)]
    nlinarith only [mul_le_mul_of_nonneg_left hL (sq_nonneg ε)]
  have hxsym (u w : RoundDomain n) : ⟪V u, X w⟫_ℝ = ⟪V w, X u⟫_ℝ := by
    change ⟪weightedH2Value p u, weightedH2X p h.1.continuous s w⟫_ℝ =
      ⟪weightedH2Value p w, weightedH2X p h.1.continuous s u⟫_ℝ
    rw [weighted_graph_green hn h p s u w, weighted_graph_green hn h p s w u, real_inner_comm]
  have hLX : 0 ≤ ⟪L v, X v⟫_ℝ := (div_nonneg (hposQ v) (by norm_num)).trans
    (weighted_cross_ge_half hn p h hs v)
  have hQcontract : Q v ≤ Q q := by
    conv_rhs => rw [hqe]
    unfold Q
    rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right,
      hxsym v e, he, real_inner_smul_left]
    have hpe : 0 ≤ ⟪ε^2 • L v, X e⟫_ℝ := he ▸ hposQ e
    linarith only [hpe, mul_nonneg (sq_nonneg ε) hLX]
  have hQid : Q e = Q v - Q q + 2 * ⟪V e, X q⟫_ℝ := by
    unfold Q
    rw [show e = q-v from rfl, map_sub, map_sub, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_sub_left, hxsym q v]
    ring
  have hQ : Q e ≤ 2 * ε * K := by
    have hVe : ‖V e‖ ≤ ε * Real.sqrt K := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rwa [mul_pow, Real.sq_sqrt hK]
    have hXq : ‖X q‖ ≤ Real.sqrt K := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rwa [Real.sq_sqrt hK]
    have hprod : ⟪V e, X q⟫_ℝ ≤ ε * K := by
      calc
        _ ≤ ‖V e‖ * ‖X q‖ := real_inner_le_norm _ _
        _ ≤ (ε * Real.sqrt K) * Real.sqrt K :=
          mul_le_mul hVe hXq (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt hK]
    linarith only [hprod, hQcontract, hQid]
  have eNeg : v - q = -e := (neg_sub q v).symm
  rw [eNeg, map_neg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  change ⟪V e, V e + ε • X e⟫_ℝ ≤ _
  rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  nlinarith only [hVE, mul_le_mul_of_nonneg_left hQ hε.le]

/-- A smooth graph value has a smooth representative of its actual charge. -/
theorem exists_smooth_graph_charge (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (s : ℝ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ q : RoundDomain n,
      weightedH2Value p q =
        weightedH2X p h.1.continuous s (smoothRoundH2 (round n) (round_support n) f hf) := by
  obtain ⟨g, hg, hG⟩ := exists_smooth_charge h s hf
  refine ⟨smoothRoundH2 (round n) (round_support n) g hg, Lp.ext ?_⟩
  apply (weightedH2Value_smooth_ae p hg).trans
  apply EventuallyEq.symm
  apply (weightedH2X_smooth_ae p h.1.continuous s hf).trans
  filter_upwards [h.2.2.1.2.1] with x hx
  rw [Xop, ← neg_mul, ← hG x hx, mul_comm (ρ x),
    mul_div_cancel_right₀ _ (h.2.2.2 x hx).1.ne']

/-- The standalone obstacle-energy conclusion (7.1), by intrinsic
resolvent smoothing. This statement concerns existence of the obstacle with
the indicated energy bound. The later heat-scale construction is separate. -/
theorem exists_obstacle_energy (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : 0 ≤ K)
    (q qX : RoundDomain n)
    (hqX : weightedH2Value p qX = weightedH2X p h.1.continuous s q)
    (hq : ⟪weightedH2L p A h.2.1.continuous q, weightedH2Value p q⟫_ℝ ≤ K)
    (hq' : ⟪weightedH2L p A h.2.1.continuous qX, weightedH2Value p qX⟫_ℝ ≤ K)
    (hX : ‖weightedH2X p h.1.continuous s q‖^2 ≤ K) :
    ∃ u : RoundDomain n,
      (∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ weightedH2Value p q x) ∧
      ‖weightedH2Value p (q - u)‖^2 + ε * s * ‖(q - u).val.2.1‖^2 +
        ε * ⟪weightedH2L p A h.2.1.continuous u, weightedH2Value p u⟫_ℝ +
        ε^2 * ⟪weightedH2L p A h.2.1.continuous u, weightedH2X p h.1.continuous s u⟫_ℝ
          ≤ 7 * ε * K := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let Z := obstacleZ p h s ε
  let qZ := q + ε • qX
  have hqZ : V qZ = Z q := by
    change V (q + ε • qX) = V q + ε • X q
    rw [map_add, map_smul, hqX]
  have hE (w : RoundDomain n) : 0 ≤ ⟪L w, V w⟫_ℝ := by
    rw [show ⟪L w, V w⟫_ℝ = ⟪V w, L w⟫_ℝ from real_inner_comm _ _]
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
  have hcharge (u : RoundDomain n) :
      ⟪L u,Z q⟫_ℝ^2 ≤ 4 * K * ⟪L u,V u⟫_ℝ := by
    rw [← hqZ, mul_comm (4 * K)]
    exact (hCS u qZ).trans (mul_le_mul_of_nonneg_left hqZE (hE u))
  obtain ⟨v, hv⟩ := exists_intrinsic_resolvent_response hn p h (pow_pos hε 2) q
  let f := V v
  have hf := resolvent_forcing_budget hn p h hs hε hK q v hq hX hv
  have hforcing (e : RoundDomain n) :
      ⟪f - V q, Z e⟫_ℝ^2 ≤ 3 * ε^2 * K * ⟪V e,Z e⟫_ℝ := by
    change ⟪V v - V q, Z e⟫_ℝ^2 ≤ _
    rw [← map_sub]
    apply (obstacleZ_cauchy_schwarz hn p h hs.le hε.le (v-q) e).trans
    apply mul_le_mul_of_nonneg_right hf
    change 0 ≤ ⟪V e, V e + ε • X e⟫_ℝ
    rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
      weighted_value_X_eq hn p h s e]
    positivity
  obtain ⟨u, _, hu, huE⟩ := exists_obstacle_estimate_of_pairing_bounds hn p h hs hε hε₁ hK
    (show (0 : ℝ) ≤ 3 by norm_num) f q hcharge hforcing
  exact ⟨u, hu, by simpa only [show (4 + 3 : ℝ) = 7 by norm_num] using huE⟩

end YauGap.Moving
