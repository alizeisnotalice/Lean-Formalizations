module

public import Gap.Moving.Obstacle
public import Gap.Moving.StressGraphEnergy

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology NNReal

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def obstacleY (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (ε : ℝ) :
    RoundDomain n →L[ℝ] Lp ℝ 2 (weighted ρ) :=
  weightedH2Value p + ε • weightedH2L p A h.2.1.continuous

def obstacleZ (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s ε : ℝ) :
    RoundDomain n →L[ℝ] Lp ℝ 2 (weighted ρ) :=
  weightedH2Value p + ε • weightedH2X p h.1.continuous s

theorem weightedH2X_smul (p : RoundDensityBounds ρ) (hρ : Continuous ρ) (c s : ℝ) :
    c • weightedH2X p hρ s = weightedH2X p hρ (c * s) := by
  apply ContinuousLinearMap.ext
  intro u
  let M := roundMul (round_support n) (fun x => (p.positiveExtension x)⁻¹)
      ((p.continuous_positiveExtension hρ).inv₀ (fun x => (p.positiveExtension_pos x).ne'))
  change c • p.volumeToWeighted (M (s • roundH2D n u)) =
    p.volumeToWeighted (M ((c * s) • roundH2D n u))
  rw [← map_smul, ← map_smul, smul_smul]

/-- The sum of the two actual Bellman obstacle operators is bijective. -/
theorem obstacle_sum_bijective (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    Function.Bijective (obstacleY p h ε + obstacleZ p h s ε) := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let T := (2 : ℝ) • V + ε • X
  let B := ε • L
  have hT : Function.Bijective T := by
    unfold T X V
    rw [weightedH2X_smul]
    exact bijective_weighted_shift hn p h.1.continuous (by norm_num) (mul_pos hε hs)
  let e := (LinearEquiv.ofBijective T.toLinearMap hT).toContinuousLinearEquivOfContinuous T.continuous
  have hbound (u : RoundDomain n) : ‖u‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖T u‖ := by
    have he : e u = T u := rfl
    have hu : e.symm (T u) = u := by rw [← he, e.symm_apply_apply]
    simpa only [ContinuousLinearEquiv.coe_coe, hu] using e.symm.toContinuousLinearMap.le_opNorm (T u)
  obtain ⟨c, hc, hcross⟩ := weighted_cross_coercive hn p h hs
  have hcross' (u : RoundDomain n) : 0 ≤ ⟪T u, B u⟫_ℝ := by
    have hPos := (weighted_value_pair_nonneg hn p h hs.le u).1
    have hLX : 0 ≤ ⟪X u, L u⟫_ℝ :=
      (real_inner_comm (L u) (X u)) ▸ ((mul_nonneg hc.le (sq_nonneg _)).trans (hcross u))
    change 0 ≤ ⟪(2 : ℝ) • V u + ε • X u, ε • L u⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right]
    exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hε.le hPos))
      (mul_nonneg hε.le (mul_nonneg hε.le hLX))
  have hbij := bijective_add_of_nonnegative_cross T B (norm_nonneg _) hT hbound hcross'
  have heq : T + B = obstacleY p h ε + obstacleZ p h s ε := by
    unfold T B obstacleY obstacleZ
    change (2 : ℝ) • V + ε • X + ε • L = (V + ε • L) + (V + ε • X)
    have htwo : (2 : ℝ) • V = V + V := by
      have he : ((1 : ℝ) + 1) • V = (1 : ℝ) • V + (1 : ℝ) • V := add_smul (1 : ℝ) 1 V
      simpa only [one_add_one_eq_two, one_smul] using he
    rw [htwo]
    abel
  rwa [heq] at hbij

/-- A fixed-input domain-norm lower bound for the cross pairing, obtained
from the actual corrected Hessian defect and the lower-order terms. -/
theorem obstacle_pair_coercive (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ c > 0, ∀ u : RoundDomain n,
      c * ‖u‖^2 ≤ ⟪obstacleY p h ε u, obstacleZ p h s ε u⟫_ℝ := by
  obtain ⟨c, hc, hCoerce⟩ := weighted_cross_coercive hn p h hs
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let M := ‖p.volumeToWeighted.symm.toContinuousLinearMap‖
  let c₀ := min (1 + M^2)⁻¹ (ε^2 * c)
  have hc₀ : 0 < c₀ := lt_min (inv_pos.mpr (by positivity)) (mul_pos (by positivity) hc)
  refine ⟨c₀, hc₀, fun u => ?_⟩
  have hM : ‖u.val.1‖ ≤ M * ‖V u‖ := by
    have he : p.volumeToWeighted.symm (V u) = u.val.1 := p.volumeToWeighted.symm_apply_apply _
    simpa only [ContinuousLinearEquiv.coe_coe, he] using
      p.volumeToWeighted.symm.toContinuousLinearMap.le_opNorm (V u)
  have hM' : c₀ * M^2 ≤ 1 := by
    calc
      c₀ * M^2 ≤ (1 + M^2)⁻¹ * M^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ (1 + M^2)⁻¹ * (1 + M^2) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by positivity))
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hv : c₀ * ‖u.val.1‖^2 ≤ ‖V u‖^2 := by
    calc
      _ ≤ c₀ * (M * ‖V u‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM 2) hc₀.le
      _ = (c₀ * M^2) * ‖V u‖^2 := by ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM' (sq_nonneg ‖V u‖)
  have hd : c₀ * ‖roundH2D n u‖^2 ≤ ε^2 * ⟪L u, X u⟫_ℝ := by
    calc
      _ ≤ (ε^2 * c) * ‖roundH2D n u‖^2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = ε^2 * (c * ‖roundH2D n u‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hCoerce u) (sq_nonneg _)
  have hjet := physical_jet_components_le hn u
  have hnorm : ‖u‖ ≤ max ‖u.val.1‖ ‖roundH2D n u‖ :=
    max_le_max le_rfl (max_le hjet.1 hjet.2)
  have hboth : c₀ * ‖u‖^2 ≤ ‖V u‖^2 + ε^2 * ⟪L u, X u⟫_ℝ := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hc₀.le).trans
    by_cases h : ‖u.val.1‖ ≤ ‖roundH2D n u‖
    · rw [max_eq_right h]
      exact hd.trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [max_eq_left (le_of_not_ge h)]
      exact hv.trans (le_add_of_nonneg_right ((mul_nonneg hc₀.le (sq_nonneg _)).trans hd))
  have hp := weighted_value_pair_nonneg hn p h hs.le u
  apply hboth.trans
  change _ ≤ ⟪V u + ε • L u, V u + ε • X u⟫_ℝ
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    show ⟪L u, V u⟫_ℝ = ⟪V u, L u⟫_ℝ from real_inner_comm _ _]
  nlinarith only [mul_nonneg hε.le hp.1, mul_nonneg hε.le hp.2]

/-- The actual Bellman equation on the round H² graph, with equality of the
maximum of the two residuals interpreted almost everywhere in (τ). -/
theorem existsUnique_roundObstacle (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (f : Lp ℝ 2 (weighted ρ)) (q : RoundDomain n) :
    ∃! u : RoundDomain n, ∀ᵐ x ∂weighted ρ,
      max (obstacleY p h ε u x - f x) (obstacleZ p h s ε u x - obstacleZ p h s ε q x) = 0 := by
  let Y := obstacleY p h ε
  let Z := obstacleZ p h s ε
  let T := Y + Z
  have hbij : Function.Bijective (Y.toLinearMap + Z.toLinearMap) :=
    obstacle_sum_bijective hn p h hs hε
  obtain ⟨c, hc, hc₀⟩ := obstacle_pair_coercive hn p h hs hε
  let γ := min (1 / 2 : ℝ) (4 * c / (1 + ‖T‖^2))
  have hγ : 0 < γ := lt_min (by norm_num) (div_pos (by positivity) (by positivity))
  have hγone : γ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hγT : γ * ‖T‖^2 ≤ 4 * c := by
    have h₂ : γ * (1 + ‖T‖^2) ≤ 4 * c :=
      (le_div_iff₀ (show 0 < 1 + ‖T‖^2 by positivity)).mp (min_le_right (1 / 2 : ℝ) _)
    nlinarith only [h₂, hγ.le]
  let k : ℝ≥0 := ⟨Real.sqrt (1 - γ), Real.sqrt_nonneg _⟩
  have hk₂ : (k : ℝ)^2 = 1 - γ := Real.sq_sqrt (sub_nonneg.mpr hγone)
  have hk : k < 1 := by
    have hh : (k : ℝ) < 1 := by
      apply (sq_lt_sq₀ k.coe_nonneg zero_le_one).mp
      rw [hk₂, one_pow]
      exact sub_lt_self 1 hγ
    exact hh
  have hcoercive (u : RoundDomain n) :
      (1 - (k : ℝ)^2) * ‖Y u + Z u‖^2 ≤ 4 * ⟪Y u, Z u⟫_ℝ := by
    rw [hk₂, sub_sub_cancel]
    change γ * ‖T u‖^2 ≤ 4 * ⟪Y u, Z u⟫_ℝ
    calc
      _ ≤ γ * (‖T‖ * ‖u‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u) 2) hγ.le
      _ = (γ * ‖T‖^2) * ‖u‖^2 := by ring
      _ ≤ (4 * c) * ‖u‖^2 := mul_le_mul_of_nonneg_right hγT (sq_nonneg _)
      _ = 4 * (c * ‖u‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc₀ u) (by norm_num)
  exact existsUnique_obstacle Y.toLinearMap Z.toLinearMap hbij hk hcoercive f (Z q)

end YauGap.Moving
