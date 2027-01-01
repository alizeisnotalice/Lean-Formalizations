module

public import Gap.Moving.WeakBivectorTransport
public import Gap.Moving.MovingScoreCS
public import Gap.Endpoint.TransferWedge

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace TensorProduct
open scoped ContDiff TensorProduct RealInnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- A positive contraction satisfies the sharper quadratic inequality
`|Ad|² ≤ ⟪Ad,d⟫`, also at singular or degenerate points. -/
theorem admissible_quadratic_contraction {x : Amb n} {T : End n} (hT : Admissible x T)
    (d : Amb n) : ‖T d‖^2 ≤ ⟪T d,d⟫ := by
  have hh := hT.2.2.1 (d-T d)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hT.2.1 (T d) d,
    real_inner_self_eq_norm_sq] at hh
  linarith only [hh,hT.2.2.2.1 (T d)]

set_option maxHeartbeats 750000 in
/-- The true quartic tangential heat contribution is bounded by the
product of the heated weight and the heated relative Dirichlet strain. -/
theorem weak_quartic_tangential_score (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {l : ℝ} (hl : 0 < l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (u : RoundDomain n) (b M : ℝ) (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M) :
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value p u)
    let E := obstacleRelativeEnergy b p A u
    ‖weakQuarticTangentialVector p A u b l x‖^2 ≤
      stressHeatApply τ W l x * stressHeatApply τ E l x := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let K := kernel n l x
  let W := obstacleWeight b (weightedH2Value p u)
  let E := obstacleRelativeEnergy b p A u
  let D := obstacleWeightedGrad b p u
  let P := fun y => K y • sphereBivector n y (A y (D y))
  let F := fun y => K y*W y
  let G := fun y => K y*E y
  have hWi := obstacleWeight_integrable p pair u b M hu
  have hEi := obstacleRelativeEnergy_integrable p pair u b M hu
  have hk := kernel_slice hn hl x
  obtain ⟨B,hB⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hk.continuous.continuousOn
  have hFi : Integrable F τ := hWi.bdd_mul hk.continuous.aestronglyMeasurable hB
  have hGi : Integrable G τ := hEi.bdd_mul hk.continuous.aestronglyMeasurable hB
  have hF₀ : 0 ≤ᵐ[τ] F := by
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (kernel_positive hn hl hx hy).le (obstacleWeight_nonneg _ _ _)
  have hG₀ : 0 ≤ᵐ[τ] G := by
    filter_upwards [pair.2.2.1.2.1,obstacleRelativeEnergy_nonneg p pair u b] with y hy he
    exact mul_nonneg (kernel_positive hn hl hx hy).le he
  have hBound : ∀ᵐ y ∂τ, ‖P y‖^2 ≤ F y*G y := by
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hA
    have hTang : ⟪y,A y (D y)⟫ = 0 := by
      rw [real_inner_comm, hA.2.1, hA.1, inner_zero_right]
    have hNorm : ‖sphereBivector n y (A y (D y))‖^2 = ‖A y (D y)‖^2 := by
      exact sphereBivector_norm_sq_tangent hn hy (by rw [real_inner_comm]; exact hTang)
    have hEnergy : W y*E y = ⟪A y (D y),D y⟫ := by
      let z := max (weightedH2Value p u y-b) 0
      have hWz : W y = z^4 := rfl
      have hDz : D y = (4*z^3) • roundH2Gradient u y := rfl
      change W y * (⟪A y (D y),D y⟫/W y) = _
      by_cases hz : z = 0
      · rw [hDz,hz,zero_pow (by norm_num),mul_zero,zero_smul,map_zero,inner_zero_left,zero_div,mul_zero]
      · have hz' : W y ≠ 0 := by rw [hWz]; exact pow_ne_zero _ hz
        field_simp [hz']
    change ‖K y • _‖^2 ≤ (K y*W y)*(K y*E y)
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hNorm,
      show (K y*W y)*(K y*E y)=K y^2*(W y*E y) by ring,hEnergy]
    exact mul_le_mul_of_nonneg_left (admissible_quadratic_contraction hA (D y)) (sq_nonneg _)
  have hD : AEStronglyMeasurable D τ := by
    have hψ : AEStronglyMeasurable (fun y => 4*(max (weightedH2Value p u y-b) 0)^3) τ := by fun_prop
    have hG := (Lp.aestronglyMeasurable (weightedH2Gradient p u)).congr (weightedH2Gradient_ae p u)
    exact hψ.smul hG
  have hMeas : AEStronglyMeasurable P τ := by
    let T := fun y => (K y) • ((sphereBivectorCLM n y).comp (A y))
    have hT : Continuous T := hk.continuous.smul
      ((sphereBivectorCLM_continuous n).clm_comp pair.2.1.continuous)
    exact (show Continuous (fun p : (Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n) × Amb n => p.1 p.2) from
      continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hT.aestronglyMeasurable.prodMk hD)
  have hIP : Integrable P τ := by
    have hMajor := (hFi.add hGi).div_const 2
    apply hMajor.mono' hMeas
    filter_upwards [hF₀,hG₀,hBound] with y hf hg hN
    change ‖P y‖ ≤ (F y+G y)/2
    have hS : ‖P y‖^2 ≤ ((F y+G y)/2)^2 := by
      nlinarith only [hN,sq_nonneg (F y-G y)]
    exact le_of_sq_le_sq hS (div_nonneg (add_nonneg hf hg) (by norm_num))
  exact integral_norm_sq_le_score_product hIP hFi hGi hF₀ hG₀ hBound

end YauGap.Moving
