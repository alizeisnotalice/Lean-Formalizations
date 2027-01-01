module

public import Gap.Moving.IntrinsicHeatContinuity
public import Gap.Moving.IntrinsicHeatEnergy
public import Gap.Moving.Scale

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace Set
open scoped InnerProductSpace NNReal Topology Interval

namespace YauGap.Moving

open YauGap.Selection.Compact YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem norm_time_average_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {θ C : ℝ} (hθ : 0 < θ) {F : ℝ → G} (hF : ∀ r ∈ Ioc θ (2*θ), ‖F r‖ ≤ C) :
    ‖θ⁻¹ • ∫ r in θ..2*θ, F r‖ ≤ C := by
  have htime : θ ≤ 2*θ := by linarith
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ) (b := 2*θ)
    (by rw [uIoc_of_le htime]; exact hF)
  have hdiff : |2*θ-θ| = θ := by rw [show 2*θ-θ = θ by ring, abs_of_pos hθ]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ)]
  calc
    _ ≤ θ⁻¹ * (C * |2*θ-θ|) := mul_le_mul_of_nonneg_left he (inv_pos.mpr hθ).le
    _ = C := by rw [hdiff, mul_comm C, ← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]

/-- The original average of the actual intrinsic heat on the graph. -/
def intrinsicHeatAverageGraph (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (θ : ℝ) (q : RoundDomain n) : RoundDomain n :=
  θ⁻¹ • ∫ r in θ..2*θ, intrinsicGraphEvolution hn p h r.toNNReal q

theorem linear_intrinsicHeatAverageGraph {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (F : RoundDomain n →L[ℝ] G) (θ : ℝ) (q : RoundDomain n) :
    F (intrinsicHeatAverageGraph hn p h θ q) =
      θ⁻¹ • ∫ r in θ..2*θ, F (intrinsicGraphEvolution hn p h r.toNNReal q) := by
  have hc : Continuous (fun r : ℝ => intrinsicGraphEvolution hn p h r.toNNReal q) :=
    (intrinsicGraphEvolution_continuous hn p h q).comp continuous_real_toNNReal
  rw [intrinsicHeatAverageGraph, map_smul, F.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]

theorem value_intrinsicHeatAverageGraph (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (θ : ℝ) (q : RoundDomain n) :
    weightedH2Value p (intrinsicHeatAverageGraph hn p h θ q) =
      obstacleForcing θ (fun r => intrinsicHeatFlow hn p h r.toNNReal) (weightedH2Value p q) := by
  rw [linear_intrinsicHeatAverageGraph, obstacleForcing]
  simp only [value_intrinsicGraphEvolution]

theorem intrinsicHeatAverage_displacement (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ K : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (q : RoundDomain n)
    (hq : ⟪weightedH2L p A h.2.1.continuous q, weightedH2Value p q⟫_ℝ ≤ K) :
    ‖weightedH2Value p (intrinsicHeatAverageGraph hn p h θ q - q)‖^2 ≤ 2 * θ * K := by
  let F := fun r : ℝ => intrinsicHeatFlow hn p h r.toNNReal (weightedH2Value p q)
  let f := weightedH2Value p q
  have hF : Continuous F :=
    (intrinsicHeatFlow_continuous_time hn p h f).comp continuous_real_toNNReal
  have hAvg : weightedH2Value p (intrinsicHeatAverageGraph hn p h θ q - q) =
      θ⁻¹ • ∫ r in θ..2*θ, F r - f := by
    rw [map_sub, value_intrinsicHeatAverageGraph]
    change θ⁻¹ • (∫ r in θ..2*θ, F r) - f = _
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      show 2*θ-θ = θ by ring, smul_sub, inv_smul_smul₀ hθ.ne']
  rw [hAvg]
  have hroot : Real.sqrt (2 * θ * K)^2 = 2 * θ * K := Real.sq_sqrt (by positivity)
  rw [← hroot]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr
  apply norm_time_average_le hθ
  intro r hr
  have hθr : 0 < r := hθ.trans hr.1
  have he := intrinsic_heat_displacement hn p h r.toNNReal q
  rw [Real.coe_toNNReal _ hθr.le] at he
  have hh : ‖F r - f‖^2 ≤ 2 * θ * K :=
    he.trans ((mul_le_mul_of_nonneg_left hq hθr.le).trans (mul_le_mul_of_nonneg_right hr.2 hK))
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rwa [hroot]

theorem intrinsicHeatAverage_X_contracts (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) (q : RoundDomain n) :
    let v := intrinsicHeatAverageGraph hn p h θ q
    ⟪weightedH2Value p v, weightedH2X p h.1.continuous s v⟫_ℝ ≤
      ⟪weightedH2Value p q, weightedH2X p h.1.continuous s q⟫_ℝ := by
  dsimp only
  rw [weighted_value_X_eq hn p h s, weighted_value_X_eq hn p h s]
  apply mul_le_mul_of_nonneg_left _ hs.le
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  change ‖(YauGap.Selection.roundH2Gradient (n := n)) (intrinsicHeatAverageGraph hn p h θ q)‖ ≤ ‖(YauGap.Selection.roundH2Gradient (n := n)) q‖
  rw [linear_intrinsicHeatAverageGraph]
  apply norm_time_average_le hθ
  intro r hr
  let t := r.toNNReal
  have ht : 0 < (t : ℝ) := by rw [Real.coe_toNNReal _ (hθ.trans hr.1).le]; exact hθ.trans hr.1
  have he := intrinsicHeatGraph_X_contracts hn p h t ht hs q
  change ‖(YauGap.Selection.roundH2Gradient (n := n)) (intrinsicGraphEvolution hn p h t q)‖ ≤ ‖(YauGap.Selection.roundH2Gradient (n := n)) q‖
  rw [intrinsicGraphEvolution_eq hn p h t ht q]
  dsimp only at he
  rw [weighted_value_X_eq hn p h s, weighted_value_X_eq hn p h s] at he
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_mul_le_mul_left he hs)

end YauGap.Moving
