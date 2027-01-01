module

public import Gap.Moving.ActualNormalScoreBudget
public import Gap.Angular.ActualProjectedScore

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff TensorProduct RealInnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The same sampled bivector line controls the projection of the weak
normal score of a genuinely integrable positive source. -/
theorem weak_projected_normal_score (hn : 0 < n)
    (pair : SmoothPair ρ A) {l : ℝ} (hl : 0 < l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {W : Amb n → ℝ} (hW : Integrable W (weighted ρ)) (hW₀ : 0 ≤ᵐ[weighted ρ] W)
    {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1) :
    ‖lineComplement e (normalScoreVector n (weighted ρ) A W l x)‖^2 ≤
      (∫ y, kernel n l x y*W y*projectedLineGap n A e y ∂weighted ρ)*
        ∫ y, normalHeatScore A l x y*W y ∂weighted ρ := by
  let τ := weighted ρ
  let k := kernel n l x
  let g := gradS k
  let B := complement A
  let C := lineComplement e
  let V := fun y => W y • sphereBivector n y (B y (g y))
  let E := fun y => normalHeatScore A l x y*W y
  let F := fun y => k y*W y*projectedLineGap n A e y
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  let f := fun y => Real.sqrt (F y)
  let z := fun y => Real.sqrt (E y)
  have hk := kernel_slice hn hl x
  have hG : Continuous g := (contDiff_gradS hk).continuous
  have hB : Continuous B := continuous_complement pair.2.1.continuous
  have hVf := sphereBivector_continuous (n := n) (f := id) continuous_id (hB.clm_apply hG)
  obtain ⟨D,hD⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hVf.continuousOn
  have hVi : Integrable V τ := hW.smul_bdd D hVf.aestronglyMeasurable hD
  have hCi : Integrable (fun y => C (V y)) τ := C.integrable_comp hVi
  have hEi : Integrable E τ := normalHeatScore_integrable_mul hn pair hl hx hW
  have hFK : Continuous (fun y => k y*projectedLineGap n A e y) :=
    hk.continuous.mul (continuous_projectedLineGap pair.2.1.continuous e)
  obtain ⟨D₁,hD₁⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hFK.continuousOn
  have hFi : Integrable F τ := by
    apply (hW.mul_bdd hFK.aestronglyMeasurable hD₁).congr
    exact ae_of_all _ fun y => by change W y*(k y*projectedLineGap n A e y) = _; dsimp only [F]; ring
  have hE₀ : 0 ≤ᵐ[τ] E := by
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1,hW₀] with y hy hAy hw
    exact mul_nonneg (div_nonneg (complement_pos hn hy hAy _) (kernel_positive hn hl hx hy).le) hw
  have hF₀ : 0 ≤ᵐ[τ] F := by
    filter_upwards [pair.2.2.1.2.1,hW₀] with y hy hw
    exact mul_nonneg (mul_nonneg (kernel_positive hn hl hx hy).le hw)
      (projectedLineGap_and_normal_CS hn pair hy he (g y)).1
  have hf2 : (fun y => (f y)^2) =ᵐ[τ] F := hF₀.mono (fun _ h => Real.sq_sqrt h)
  have hz2 : (fun y => (z y)^2) =ᵐ[τ] E := hE₀.mono (fun _ h => Real.sq_sqrt h)
  have hf : MemLp f 2 τ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hFi.aestronglyMeasurable)).2 (hFi.congr hf2.symm)
  have hz : MemLp z 2 τ := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hEi.aestronglyMeasurable)).2 (hEi.congr hz2.symm)
  have hfz : Integrable (fun y => f y*z y) τ := memLp_one_iff_integrable.mp (hf.mul hz)
  have hCS : ∀ᵐ y ∂τ, ‖C (V y)‖ ≤ f y*z y := by
    filter_upwards [pair.2.2.1.2.1,hf2,hz2] with y hy hfy hzy
    apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow,hfy,hzy]
    have hk₀ := kernel_positive hn hl hx hy
    have hC' := (projectedLineGap_and_normal_CS hn pair hy he (g y)).2.2
    change ‖C (W y • sphereBivector n y (B y (g y)))‖^2 ≤ F y*E y
    rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have hEq : F y*E y = (W y)^2*(projectedLineGap n A e y*⟪B y (g y),g y⟫_ℝ) := by
      change (k y*W y*projectedLineGap n A e y)*(⟪B y (g y),g y⟫_ℝ / k y * W y) = _
      have he : k y ≠ 0 := hk₀.ne'
      field_simp [he]
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hC' (sq_nonneg _)
  have hN := (norm_integral_le_integral_norm (μ := τ) (fun y => C (V y))).trans
    (integral_mono_ae hCi.norm hfz hCS)
  have hH := integral_abs_mul_le_sqrt_mul_sqrt hf hz
  simp only [f,z,abs_of_nonneg (Real.sqrt_nonneg _)] at hH
  have hH' := hN.trans hH
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hH' 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),integral_congr_ae hf2,integral_congr_ae hz2] at hSq
  change ‖C (normalScoreVector n τ A W l x)‖^2 ≤ _
  rw [normalScoreVector,map_neg,norm_neg,← C.integral_comp_comm hVi]
  exact hSq

end YauGap.Moving
