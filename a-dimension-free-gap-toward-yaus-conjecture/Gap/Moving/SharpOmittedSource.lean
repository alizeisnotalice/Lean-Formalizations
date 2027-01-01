module

public import Gap.Moving.SharpOmittedStrainSource
public import Gap.Moving.WeakCutoffHeatTransport

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The mass source removed by the true high-level cutoff. -/
def sharpHighObstacleWeight (s t b : ℝ) (p : RoundDensityBounds ρ) (u : RoundDomain n)
    (v : Amb n → ℝ) (x : Amb n) : ℝ :=
  sharpHighMovingCutoff s t v x * obstacleWeight b (weightedH2Value p u) x

/-- Genuine omitted weight and derivative inputs for the weak heat
decomposition, with the same sharply supported positive mass law. -/
theorem actual_sharp_high_obstacle_source (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A)
    {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K)
    (hE : (∫ y, ⟪A y (Selection.roundH2Gradient u y),Selection.roundH2Gradient u y⟫_ℝ
      ∂weighted ρ) ≤ 9*K)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) :
    let τ := weighted ρ
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
    let F := sharpHighObstacleWeight s t b p u v
    let G := sharpHighObstacleGradient s t b p u v
    let μ := τ.withDensity (fun y => ENNReal.ofReal (F y))
    (∀ y, 0 ≤ F y) ∧ MemLp F 2 τ ∧ Integrable F τ ∧
      Integrable G τ ∧
      μ univ ≤ ENNReal.ofReal (M^2*K) ∧
      (∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n ∧ (t^18)⁻¹ ≤ v y/s) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
  let χ := sharpHighMovingCutoff s t v
  let F := sharpHighObstacleWeight s t b p u v
  let G := sharpHighObstacleGradient s t b p u v
  let W := obstacleWeight b (weightedH2Value p u)
  let E := obstacleWeightedGrad b p u
  let μ := τ.withDensity (fun y => ENNReal.ofReal (F y))
  have huM : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hy hz
    exact hy.trans ((le_abs_self _).trans hz)
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hEi := obstacleWeightedGrad_integrable p pair u (b := b) huM
  have hχ (y : Amb n) : χ y ∈ Icc (0:ℝ) 1 := sharpHighScalarCutoff_mem_Icc _ _
  have hχM : AEStronglyMeasurable χ τ ∧ AEStronglyMeasurable (gradS χ) τ :=
    uniform_jet_aestronglyMeasurable pair.2.2.1.2.1
      (fun δ hδ => actual_sharpHighMovingCutoff_approx hn p pair hs hε hb hM
        u q hq hq₀ hu ht (by linarith only [ht,htU]) hδ)
  have hF₀ (y : Amb n) : 0 ≤ F y := mul_nonneg (hχ y).1 (obstacleWeight_nonneg _ _ _)
  have hFW (y : Amb n) : F y ≤ W y :=
    mul_le_of_le_one_left (obstacleWeight_nonneg _ _ _) (hχ y).2
  have hFi : Integrable F τ := hWi.mono' (hχM.1.mul hWi.aestronglyMeasurable)
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hF₀ y)]; exact hFW y)
  have hFLp : MemLp F 2 τ := by
    refine (memLp_const (μ := τ) (p := (2 : ℝ≥0∞)) (M^4:ℝ)).mono' hFi.aestronglyMeasurable ?_
    filter_upwards [huM] with y hy
    rw [Real.norm_of_nonneg (hF₀ y)]
    exact (hFW y).trans (pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith only [hb,hy]) hM) _)
  have hGi : Integrable G τ := by
    refine (hEi.bdd_smul 1 hχM.1 (ae_of_all _ fun y => ?_)).add
      (hWi.smul_bdd _ hχM.2 (pair.2.2.1.2.1.mono fun y hy =>
        actual_sharpHighMovingCutoff_grad hn p pair hs hε hb hM u q hq hq₀ hu ht htU hD hy))
    rw [Real.norm_of_nonneg (hχ y).1]
    exact (hχ y).2
  have hBud := (actual_obstacle_mass_budget hn p pair hs hε hb hM u q hq hqK hu hE).2.1
  refine ⟨hF₀,hFLp,hFi,hGi,?_,?_⟩
  · change (τ.withDensity (fun y => ENNReal.ofReal (F y))) univ ≤ _
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF₀)]
    exact ENNReal.ofReal_le_ofReal ((integral_mono hFi hWi hFW).trans hBud)
  · have hμ : μ ≪ τ := withDensity_absolutelyContinuous _ _
    have hS : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n := hμ.ae_le pair.2.2.1.2.1
    refine hS.and ?_
    have hv : Continuous v := by
      obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
      exact (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht
        (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
    let low := {y : Amb n | v y/s < (t^18)⁻¹}
    have hLow : MeasurableSet low := measurableSet_lt (hv.measurable.div_const _) measurable_const
    have hZ : μ low = 0 := by
      rw [show μ = τ.withDensity (fun y => ENNReal.ofReal (F y)) from rfl,withDensity_apply _ hLow]
      have he : (fun y => ENNReal.ofReal (F y)) =ᵐ[τ.restrict low] fun _ => 0 := by
        filter_upwards [ae_restrict_mem hLow] with y hy
        rw [show F y = 0 by
          change sharpHighMovingCutoff s t v y*W y = 0
          rw [sharpHighMovingCutoff_low hs ht (show v y/s < (t^18)⁻¹ from hy).le,zero_mul],
          ENNReal.ofReal_zero]
      rw [lintegral_congr_ae he,lintegral_zero]
    exact ae_iff.mpr (by simpa only [compl_ofPred,not_le] using hZ)

end YauGap.Moving
