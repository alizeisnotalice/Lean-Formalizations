module

public import Gap.Moving.OmittedStrainIntegrable
public import Gap.Moving.UnprojectedNormalScore
public import Gap.Moving.GeneralTangentialScore

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace TensorProduct
open scoped ContDiff ENNReal NNReal InnerProductSpace TensorProduct

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry

set_option maxHeartbeats 950000 in
/-- The omitted high-weight gradient, decomposed in the genuine Killing
components, with the original relative strain in the tangential term. -/
theorem actual_omitted_heat_gradient_split {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K)
    (hE : (∫ y, ⟪A y (Selection.roundH2Gradient u y),Selection.roundH2Gradient u y⟫_ℝ
      ∂weighted ρ) ≤ 9*K)
    {t l : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) (hl : 0 < l)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let τ := weighted ρ
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
    let W := obstacleWeight b (weightedH2Value p u)
    let F := sharpHighObstacleWeight s t b p u v
    let G := sharpHighObstacleGradient s t b p u v
    let S := sharpHighObstacleStrain s t b p A u v
    let H := stressHeatApply τ
    let N := fun (f : Amb n → ℝ) => ∫ y, normalHeatScore A l x y*f y ∂τ
    let P := ∫ y, kernel n l x y • sphereBivector n y (A y (G y)) ∂τ
    let R := normalScoreVector n τ A F l x
    sphereBivector n x (gradS (H F l) x) = P+R ∧
      ‖P‖^2 ≤ H W l x*H S l x ∧
      ‖R‖^2 ≤ H F l x*N W := by
  let τ := weighted ρ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
  let W := obstacleWeight b (weightedH2Value p u)
  let χ := sharpHighMovingCutoff s t v
  let F := sharpHighObstacleWeight s t b p u v
  let G := sharpHighObstacleGradient s t b p u v
  let S := sharpHighObstacleStrain s t b p A u v
  let H := stressHeatApply τ
  let N := fun (f : Amb n → ℝ) => ∫ y, normalHeatScore A l x y*f y ∂τ
  let P := ∫ y, kernel n l x y • sphereBivector n y (A y (G y)) ∂τ
  let R := normalScoreVector n τ A F l x
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hy hz
    exact hy.trans ((le_abs_self _).trans hz)
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hSrc := actual_sharp_high_obstacle_source hn p pair hs hε hb hM u q hq hq₀ hu hqK hE ht htU hD
  have hF₀ : ∀ y, 0 ≤ F y := hSrc.1
  have hFi : Integrable F τ := hSrc.2.2.1
  have hGi : Integrable G τ := hSrc.2.2.2.1
  have hS := sharp_omitted_strain_integrable p pair u huM hGi
    (pair.2.2.1.2.1.mono fun y hy => actual_sharpHighMovingCutoff_grad hn p pair hs hε hb hM u q hq hq₀ hu ht htU hD hy)
  have hS₀ : 0 ≤ᵐ[τ] S := hS.2.1
  have hSi : Integrable S τ := hS.1
  have hWeak (a d : Amb n) {k : Amb n → ℝ} (hk : ContDiff ℝ ∞ k) :
      (∫ y, F y*fderiv ℝ k y (A y (planeKilling a d y)) ∂τ) =
        -(∫ y, k y*⟪G y,A y (planeKilling a d y)⟫_ℝ ∂τ) :=
    weak_Killing_IBP_approx_cutoff_quartic p pair u huM a d hk
      (fun δ hδ => actual_sharpHighMovingCutoff_approx hn p pair hs hε hb hM
        u q hq hq₀ hu ht (by linarith only [ht,htU]) hδ)
  have hN : N F ≤ N W := by
    apply integral_mono_ae (normalHeatScore_integrable_mul hn pair hl hx hFi)
      (normalHeatScore_integrable_mul hn pair hl hx hWi)
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hAy
    have hFW : F y ≤ W y := mul_le_of_le_one_left (obstacleWeight_nonneg _ _ _)
      (sharpHighScalarCutoff_mem_Icc (s/t^18) (v y)).2
    exact mul_le_mul_of_nonneg_left hFW
      (div_nonneg (complement_pos hn hy hAy _) (kernel_positive hn hl hx hy).le)
  change sphereBivector n x (gradS (H F l) x) = P+R ∧
      ‖P‖^2 ≤ H W l x*H S l x ∧ ‖R‖^2 ≤ H F l x*N W
  refine ⟨stressHeatApply_weak_bivector hn pair hFi hGi hl x hWeak,
    weak_tangential_score_with_mass hn pair hl hx hWi hSi hGi
      (ae_of_all _ fun y => obstacleWeight_nonneg _ _ y) hS₀ (ae_of_all _ hS.2.2),?_⟩
  exact (weak_unprojected_normal_score hn pair hl hx hFi (ae_of_all _ hF₀)).trans
    (mul_le_mul_of_nonneg_left hN (stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1 (ae_of_all _ hF₀)))

end YauGap.Moving
