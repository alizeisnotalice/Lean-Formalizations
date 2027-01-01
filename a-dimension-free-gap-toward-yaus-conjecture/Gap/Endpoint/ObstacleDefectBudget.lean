module

public import Gap.Endpoint.GraphDefect
public import Gap.Moving.HeatObstacle

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory InnerProductSpace Geometry Moving Selection
open scoped InnerProductSpace ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem weightedCenteredValue_norm_le [IsProbabilityMeasure (weighted ρ)]
    (p : RoundDensityBounds ρ) (v : RoundDomain n) :
    ‖weightedCenteredValue p v‖ ≤ ‖weightedH2Value p v‖ := by
  let V := weightedH2Value p
  let o := lpOne (weighted ρ)
  let a := lpMean (weighted ρ) (V v)
  have ho : ‖o‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact lpMean_one
  have hc : ⟪V v, o⟫_ℝ = a := real_inner_comm _ _
  rw [weightedCenteredValue_apply]
  change ‖V v - a • o‖ ≤ ‖V v‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ho, mul_one,
    real_inner_smul_right, hc]
  nlinarith only [sq_nonneg a]

/-- The defect-sensitive obstacle estimate (P:7) on the actual volume
Sobolev graph. The heat forcing and the two obstacle residuals are the
ones in the spherical construction of §7. -/
theorem exists_round_obstacle_defect_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)]
    {s ε K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : 0 ≤ K)
    (q qX : RoundDomain n)
    (hqX : weightedH2Value p qX = weightedH2X p h.1.continuous s q)
    (hq : ⟪weightedH2L p A h.2.1.continuous q, weightedH2Value p q⟫_ℝ ≤ K)
    (hq' : ⟪weightedH2L p A h.2.1.continuous qX, weightedH2Value p qX⟫_ℝ ≤ K)
    (hX : ‖weightedH2X p h.1.continuous s q‖ ^ 2 ≤ K) :
    let V := weightedH2Value p
    let L := weightedH2L p A h.2.1.continuous
    let Z := obstacleZ p h s ε
    let f := V (intrinsicHeatAverageGraph hn p h (ε^2) q)
    ∃ u : RoundDomain n,
      (∀ᵐ x ∂weighted ρ, max (obstacleY p h ε u x - f x) (Z u x - Z q x) = 0) ∧
      (∀ᵐ x ∂weighted ρ, V u x ≤ V q x) ∧
      (∀ᵐ x ∂weighted ρ, 0 ≤ Z (q-u) x) ∧
      (‖V (q-u)‖ ^ 2 + s * ‖(q-u).val.2.1‖ ^ 2 + ⟪L (q-u), V (q-u)⟫_ℝ
        ≤ graphDefectPair p h.2.1.continuous q q + 17 * Real.sqrt ε * K) := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let Z := obstacleZ p h s ε
  let f₀ := intrinsicHeatAverageGraph hn p h (ε^2) q
  let f := V f₀
  let E (u v : RoundDomain n) := ⟪L u, V v⟫_ℝ
  let B := graphDefectPair p h.2.1.continuous
  let cv := weightedCenteredValue p
  obtain ⟨u, hu, hBelow, hbudget⟩ := heat_obstacle_energy hn p h hs hε hε₁ hK q qX hqX hq hq' hX
  let e := q - u
  let ae := ⟪V e, Z e⟫_ℝ
  let me := ‖V e‖ ^ 2
  let ge := s * ‖e.val.2.1‖ ^ 2
  have hae : ae = me + ε * ge := by
    change ⟪V e, V e + ε • X e⟫_ℝ = _
    rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
      weighted_value_X_eq hn p h s e]
  have hme : 0 ≤ me := sq_nonneg _
  have hge : 0 ≤ ge := mul_nonneg hs.le (sq_nonneg _)
  have hae₀ : 0 ≤ ae := by rw [hae]; positivity
  have hcross : 0 ≤ ⟪L u, X u⟫_ℝ := by
    obtain ⟨c, hc, H⟩ := weighted_cross_coercive hn p h hs
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (H u)
  have hE (v : RoundDomain n) : 0 ≤ E v v := by
    change 0 ≤ ⟪L v, V v⟫_ℝ
    rw [real_inner_comm]
    exact (weighted_value_pair_nonneg hn p h hs.le v).1
  rw [mul_assoc ε s] at hbudget
  change me + ε * ge + ε * E u u + ε ^ 2 * ⟪L u, X u⟫_ℝ ≤ 9 * ε * K at hbudget
  have hmass : me ≤ 9 * ε * K := by
    linarith only [hbudget, mul_nonneg hε.le hge, mul_nonneg hε.le (hE u),
      mul_nonneg (sq_nonneg ε) hcross]
  have hU : E u u ≤ 9 * K := by
    apply (mul_le_mul_iff_left₀ hε).mp
    linarith only [hbudget, hme, mul_nonneg hε.le hge, mul_nonneg (sq_nonneg ε) hcross]
  have hboundCVq : ‖cv q‖ ≤ 2 * Real.sqrt K := by
    have H := weighted_graph_half hn h p q
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hK]
    linarith only [H, hq, hK]
  have hboundCVe : ‖cv e‖ ≤ 3 * Real.sqrt ε * Real.sqrt K := by
    refine (weightedCenteredValue_norm_le p e).trans ?_
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hε.le]
    change me ≤ _
    nlinarith only [hmass]
  have hpair : ⟪cv q, cv e⟫_ℝ / 2 ≤ 3 * Real.sqrt ε * K := by
    have hi := (le_abs_self ⟪cv q, cv e⟫_ℝ).trans (abs_real_inner_le_norm (cv q) (cv e))
    have hb := mul_le_mul hboundCVq hboundCVe (norm_nonneg _) (by positivity)
    have heq : (2 * Real.sqrt K) * (3 * Real.sqrt ε * Real.sqrt K) =
        6 * Real.sqrt ε * K := by
      rw [show (2 * Real.sqrt K) * (3 * Real.sqrt ε * Real.sqrt K) =
        6 * Real.sqrt ε * (Real.sqrt K)^2 by ring, Real.sq_sqrt hK]
    linarith only [hi, hb, heq]
  have hBqe : B q e ≤ (B q q + E e e) / 2 := by
    have hpos := graphDefectPair_nonneg hn p h q
    have hBLe : B e e ≤ E e e := by
      unfold B graphDefectPair E
      rw [real_inner_self_eq_norm_sq]
      linarith only [sq_nonneg ‖cv e‖]
    have H := (graphDefectPair_sq_le hn p h q e).trans
      (mul_le_mul_of_nonneg_left hBLe hpos)
    apply le_of_not_gt
    intro hbad
    have hnonneg : 0 ≤ (B q q + E e e) / 2 := by linarith only [hpos, hE e]
    have hbadSq := (sq_lt_sq₀ hnonneg (hnonneg.trans hbad.le)).mpr hbad
    nlinarith only [H, hbadSq, sq_nonneg (B q q - E e e)]
  have hEqe : E q e ≤ (B q q + E e e) / 2 + 3 * Real.sqrt ε * K := by
    have heq : E q e = B q e + ⟪cv q, cv e⟫_ℝ / 2 := by
      unfold E B graphDefectPair cv
      ring
    rw [heq]
    exact add_le_add hBqe hpair
  have hUqX : ⟪L u, X q⟫_ℝ ≤ 3 * K := by
    rw [← hqX]
    have H := (form_cauchy_schwarz V L (weighted_graph_L_symm hn h p) hE u qX).trans
      (mul_le_mul hU hq' (hE qX) (by positivity : 0 ≤ 9 * K))
    by_contra! hbad
    have h₁ := (sq_lt_sq₀ (by positivity : 0 ≤ 3 * K) ((by positivity : 0 ≤ 3 * K).trans hbad.le)).mpr hbad
    nlinarith only [H, h₁]
  have hvq : ⟪f - V q, Z e⟫_ℝ ^ 2 ≤ (5 * ε^2 * K) * ae := by
    change ⟪V f₀ - V q, Z e⟫_ℝ ^ 2 ≤ _
    rw [← map_sub]
    exact (obstacleZ_cauchy_schwarz hn p h hs.le hε.le (f₀-q) e).trans
      (mul_le_mul_of_nonneg_right (heat_obstacle_forcing_budget hn p h hs hε hK q hq hX) hae₀)
  have hheat : -⟪f - V q, Z e⟫_ℝ ≤ (ae + 5 * ε^2 * K) / 2 := by
    by_contra! hbad
    have h₀ : 0 ≤ (ae + 5 * ε^2 * K) / 2 := by positivity
    have h₁ := (sq_lt_sq₀ h₀ (h₀.trans hbad.le)).mpr hbad
    nlinarith only [hvq, h₁, sq_nonneg (ae - 5 * ε^2 * K)]
  have hidentity : ae + ε * E e e + ε^2 * ⟪L u, X u⟫_ℝ =
      ε * E q e + ε^2 * ⟪L u, X q⟫_ℝ - ⟪f - V q, Z e⟫_ℝ := by
    have H := obstacle_energy_identity p h hu
    change ⟪V (u-q), Z (u-q)⟫_ℝ + ε * E u u + ε^2 * ⟪L u, X u⟫_ℝ =
      ε * ⟪L u, Z q⟫_ℝ + ⟪f - V q, Z (u-q)⟫_ℝ at H
    rw [show u-q = -e by simp [e], map_neg, map_neg, inner_neg_left, inner_neg_right,
      neg_neg, inner_neg_right] at H
    change ae + ε * E u u + ε^2 * ⟪L u, X u⟫_ℝ =
      ε * ⟪L u, V q + ε • X q⟫_ℝ - ⟪f - V q, Z e⟫_ℝ at H
    rw [inner_add_right, real_inner_smul_right] at H
    have hbil : E e e - E q e = E u u - E u q := by
      unfold E e
      simp only [map_sub, inner_sub_left, inner_sub_right]
      ring
    change ae + ε * E u u + ε^2 * ⟪L u, X u⟫_ℝ =
      ε * (E u q + ε * ⟪L u, X q⟫_ℝ) - ⟪f - V q, Z e⟫_ℝ at H
    linear_combination H + ε * hbil
  have hsmall : ε ≤ Real.sqrt ε := by
    apply (sq_le_sq₀ hε.le (Real.sqrt_nonneg ε)).mp
    rw [Real.sq_sqrt hε.le]
    rw [pow_two]
    exact mul_le_of_le_one_right hε.le hε₁
  have hfinal : ε * (me + ge + E e e) ≤ ε * (B q q + 17 * Real.sqrt ε * K) := by
    have h₁ := mul_le_mul_of_nonneg_left hEqe hε.le
    have h₂ := mul_le_mul_of_nonneg_left hUqX (sq_nonneg ε)
    have h₃ := mul_le_mul_of_nonneg_right hε₁ hme
    have h₄ := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hε.le hK)
    nlinarith only [h₁, h₂, h₃, h₄, hheat, hidentity, hae,
      mul_nonneg (sq_nonneg ε) hcross]
  refine ⟨u, hu, hBelow, ?_, le_of_mul_le_mul_left hfinal hε⟩
  rw [map_sub]
  filter_upwards [hu, Lp.coeFn_sub (Z q) (Z u)] with x hx hsub
  rw [hsub]
  exact sub_nonneg.mpr (sub_nonpos.mp ((le_max_right _ _).trans_eq hx))

end YauGap.Endpoint
