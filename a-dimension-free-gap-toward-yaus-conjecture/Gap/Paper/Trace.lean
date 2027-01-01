module
public import Gap.Paper.AbsoluteDensity
public import Gap.Geometry.HeatTraceActual

/-! # Corollary 2.3. All three trace estimates in integral form -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace YauGap.Paper
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Recovery

theorem corollary_2_3 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (τ : Measure (Amb n)) (A : Amb n → End n),
      IsStress τ A → ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f → ∀ t : ℝ, 0 < t → t ≤ 1 →
        let L := ∫ x, f x ^ 2 ∂round n
        let G := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
        Real.sqrt (∫ x, (f x - heatApply (kernel n) t f x)^2 ∂τ) ≤
          C * t ^ (1/4 : ℝ) * Real.sqrt G ∧
        Real.sqrt (∫ x, f x ^ 2 ∂τ) ≤ C * Real.sqrt (L+G) ∧
        |(∫ y, heatMass τ t y * f y ^ 2 ∂round n) - (∫ y, f y ^ 2 ∂τ)| ≤
          C * t ^ (1/4 : ℝ) * (L+G) := by
  obtain ⟨C,hC,h⟩ := round_scalar_trace_corollary
  refine ⟨C,hC,?_⟩
  intro n hn τ A hA f hf t ht ht'
  have hK := actual_heat_kernel (show 0 < n by omega)
  let U := stressHeatLp hA hK hf
  have hu : U 0 =ᵐ[τ] f := by
    filter_upwards [stressHeatLp_ae hA hK hf (le_refl (0:ℝ))] with x hx
    simpa [heatApply] using hx
  have hv : U t =ᵐ[τ] heatApply (kernel n) t f := stressHeatLp_ae hA hK hf ht.le
  have hm : Real.sqrt (∫ x, f x ^ 2 ∂τ) = ‖U 0‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (U 0)),real_Lp_normSq]
    apply congrArg Real.sqrt
    exact integral_congr_ae (hu.symm.mono fun x hx => congrArg (fun z : ℝ => z ^ 2) hx)
  have hd : Real.sqrt (∫ x, (f x - heatApply (kernel n) t f x)^2 ∂τ) = ‖U 0 - U t‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (U 0 - U t)),real_Lp_normSq]
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards [hu,hv,Lp.coeFn_sub (U 0) (U t)] with x h₁ h₂ h₃
    simp only [h₃,Pi.sub_apply,h₁,h₂]
  have hr : heatMass τ t = fun y => ∫ x, kernel n t x y ∂τ := by
    funext y
    exact integral_congr_ae (ae_of_all _ fun x => kernel_symm t y x)
  rw [hd,hm,hr]
  exact h n hn τ A hA f hf t ht ht'

end YauGap.Paper
