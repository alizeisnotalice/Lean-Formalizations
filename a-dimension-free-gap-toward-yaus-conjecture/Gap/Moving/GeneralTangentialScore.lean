module

public import Gap.Moving.TangentialHeatScore

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace TensorProduct
open scoped ContDiff TensorProduct RealInnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 750000 in
/-- Tangential Killing transport for an integrable weak derivative,
with the original mass density in the relative energy denominator. -/
theorem weak_tangential_score_with_mass (hn : 0 < n)
    (pair : SmoothPair ρ A) {l : ℝ} (hl : 0 < l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {W E : Amb n → ℝ} {D : Amb n → Amb n}
    (hWi : Integrable W (weighted ρ)) (hEi : Integrable E (weighted ρ))
    (hDi : Integrable D (weighted ρ)) (hW₀ : 0 ≤ᵐ[weighted ρ] W)
    (hE₀ : 0 ≤ᵐ[weighted ρ] E)
    (hProd : ∀ᵐ y ∂weighted ρ, W y*E y = ⟪A y (D y),D y⟫_ℝ) :
    ‖∫ y, kernel n l x y • sphereBivector n y (A y (D y)) ∂weighted ρ‖^2 ≤
      stressHeatApply (weighted ρ) W l x * stressHeatApply (weighted ρ) E l x := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let K := kernel n l x
  let P := fun y => K y • sphereBivector n y (A y (D y))
  let F := fun y => K y*W y
  let G := fun y => K y*E y
  have hk := kernel_slice hn hl x
  obtain ⟨B,hB⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hk.continuous.continuousOn
  have hFi : Integrable F τ := hWi.bdd_mul hk.continuous.aestronglyMeasurable hB
  have hGi : Integrable G τ := hEi.bdd_mul hk.continuous.aestronglyMeasurable hB
  have hF₀ : 0 ≤ᵐ[τ] F := by
    filter_upwards [pair.2.2.1.2.1,hW₀] with y hy hw
    exact mul_nonneg (kernel_positive hn hl hx hy).le hw
  have hG₀ : 0 ≤ᵐ[τ] G := by
    filter_upwards [pair.2.2.1.2.1,hE₀] with y hy he
    exact mul_nonneg (kernel_positive hn hl hx hy).le he
  have hBound : ∀ᵐ y ∂τ, ‖P y‖^2 ≤ F y*G y := by
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1,hProd] with y hy hA hEnergy
    have hTang : ⟪y,A y (D y)⟫ = 0 := by
      rw [real_inner_comm, hA.2.1, hA.1, inner_zero_right]
    have hNorm : ‖sphereBivector n y (A y (D y))‖^2 = ‖A y (D y)‖^2 := by
      exact sphereBivector_norm_sq_tangent hn hy (by rw [real_inner_comm]; exact hTang)
    change ‖K y • _‖^2 ≤ (K y*W y)*(K y*E y)
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hNorm,
      show (K y*W y)*(K y*E y)=K y^2*(W y*E y) by ring,hEnergy]
    exact mul_le_mul_of_nonneg_left (admissible_quadratic_contraction hA (D y)) (sq_nonneg _)
  have hMeas : AEStronglyMeasurable P τ := by
    let T := fun y => (K y) • ((sphereBivectorCLM n y).comp (A y))
    have hT : Continuous T := hk.continuous.smul
      ((sphereBivectorCLM_continuous n).clm_comp pair.2.1.continuous)
    exact (show Continuous (fun p : (Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n) × Amb n => p.1 p.2) from
      continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hT.aestronglyMeasurable.prodMk hDi.aestronglyMeasurable)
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
