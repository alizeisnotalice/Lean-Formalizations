module

public import Gap.Moving.SharpHighObstacleStrain
public import Gap.Moving.CutoffTransitionBound
public import Gap.Moving.UniformJetMeasurable

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace YauGap.Moving

/-- The derivative source of the omitted high weight is a genuine finite
positive law with the stated budget and the sharp high-level support. -/
theorem actual_sharp_high_obstacle_strain_source {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K)
    (hE : (∫ y, ⟪A y (Selection.roundH2Gradient u y),Selection.roundH2Gradient u y⟫_ℝ ∂weighted ρ) ≤ 9*K)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
    let ν := (weighted ρ).withDensity (fun y => ENNReal.ofReal (sharpHighObstacleStrain s t b p A u v y))
    ν univ ≤ ENNReal.ofReal ((288+2*(68*(D:ℝ)/Real.log 2)^2/t)*M^2*K) ∧
      ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt n ∧ (t^18)⁻¹ ≤ v y/s := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
  let τ := weighted ρ
  let S := sharpHighObstacleStrain s t b p A u v
  let ν := τ.withDensity (fun y => ENNReal.ofReal (S y))
  let W := obstacleWeight b (weightedH2Value p u)
  let E := obstacleRelativeEnergy b p A u
  let J := 68*(D:ℝ)/Real.log 2/Real.sqrt t
  let F := fun y => 2*E y+2*W y*J^2
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  have huM : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hy hz
    exact hy.trans ((le_abs_self _).trans hz)
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hEi := obstacleRelativeEnergy_integrable p pair u b M huM
  have hW₀ : 0 ≤ᵐ[τ] W := ae_of_all _ (fun _ => obstacleWeight_nonneg _ _ _)
  have hE₀ : 0 ≤ᵐ[τ] E := obstacleRelativeEnergy_nonneg p pair u b
  have hFi : Integrable F τ := by
    have he : F = fun y => 2*E y+(2*J^2)*W y := by funext y; dsimp only [F]; ring
    rw [he]
    exact (hEi.const_mul 2).add (hWi.const_mul (2*J^2))
  have hF₀ : 0 ≤ᵐ[τ] F := by
    filter_upwards [hW₀,hE₀] with y hy he
    exact add_nonneg (mul_nonneg (by norm_num) he) (mul_nonneg (mul_nonneg (by norm_num) hy) (sq_nonneg _))
  have hS : ∀ᵐ y ∂τ, S y ≤ F y := by
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy ha
    exact (sharpHighObstacleStrain_le p u ha
      (actual_sharpHighMovingCutoff_grad hn p pair hs hε hb hM u q hq hq₀ hu ht htU hD hy)).2
  have hBud := actual_obstacle_mass_budget hn p pair hs hε hb hM u q hq hqK hu hE
  have hBd : (∫ y, F y ∂τ) ≤ (288+2*(68*(D:ℝ)/Real.log 2)^2/t)*M^2*K := by
    have hFe : F = fun y => 2*E y+(2*J^2)*W y := by funext y; dsimp only [F]; ring
    rw [hFe,integral_add (hEi.const_mul _) (hWi.const_mul _),integral_const_mul,integral_const_mul]
    have hJ : J^2 = (68*(D:ℝ)/Real.log 2)^2/t := by dsimp only [J]; rw [div_pow,Real.sq_sqrt ht.le]
    have h₁ := mul_le_mul_of_nonneg_left hBud.2.2.1 (by norm_num : (0:ℝ)≤2)
    have h₂ := mul_le_mul_of_nonneg_left hBud.2.1 (show 0 ≤ 2*J^2 by positivity)
    rw [hJ] at h₂ ⊢
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  change ν univ ≤ _ ∧ _
  constructor
  · rw [show ν = τ.withDensity (fun y => ENNReal.ofReal (S y)) from rfl,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    refine (lintegral_mono_ae (hS.mono fun y hy => ENNReal.ofReal_le_ofReal hy)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hFi hF₀]
    exact ENNReal.ofReal_le_ofReal hBd
  · have hν : ν ≪ τ := withDensity_absolutelyContinuous _ _
    have hSphere : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt n := hν.ae_le pair.2.2.1.2.1
    refine hSphere.and ?_
    have hv : Continuous v := by
      obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Amb n)) (r := Real.sqrt n)).mpr
        (Real.sqrt_nonneg _)
      exact (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht
        (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
    let low := {y : Amb n | v y/s < (t^18)⁻¹}
    have hLow : MeasurableSet low := measurableSet_lt (hv.measurable.div_const _) measurable_const
    have hN : ν low = 0 := by
      rw [show ν = τ.withDensity (fun y => ENNReal.ofReal (S y)) from rfl,withDensity_apply _ hLow]
      have he : (fun y => ENNReal.ofReal (S y)) =ᵐ[τ.restrict low] fun _ => 0 := by
        filter_upwards [ae_restrict_of_ae (s := low) pair.2.2.1.2.1,ae_restrict_mem hLow] with y hy hlo
        have hd := hv.continuousAt (x := y)
        have hle : v y/s < (t^18)⁻¹ := hlo
        have hχ := sharpHighMovingCutoff_low hs ht hle.le
        have hdχ := sharpHighMovingCutoff_grad_zero_low hs ht hd hle
        have hz : S y = 0 := by
          simp [S,sharpHighObstacleStrain,sharpHighObstacleGradient,hχ,hdχ]
        rw [hz,ENNReal.ofReal_zero]
      rw [lintegral_congr_ae he,lintegral_zero]
    exact ae_iff.mpr (by simpa only [compl_setOf,not_le] using hN)

end YauGap.Moving
