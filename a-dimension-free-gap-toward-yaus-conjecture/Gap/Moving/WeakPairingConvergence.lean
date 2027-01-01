module

public import Gap.Moving.LpFiberConvergence
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YauGap.Moving

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Products with bounded vector-valued coefficients are continuous under
strong L² convergence and almost everywhere convergence of the coefficient. -/
theorem tendsto_weighted_inner_coeff {a : ℕ → X → ℝ} {b : X → ℝ}
    (ha : ∀ j, AEStronglyMeasurable (a j) μ) (hb : AEStronglyMeasurable b μ)
    (hab : ∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (𝓝 (b x)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) {M : ℝ} (hM : 0 ≤ M) (hφM : ∀ x, |φ x| ≤ M)
    (B : X → F →L[ℝ] F) (hB : AEStronglyMeasurable B μ) {C : ℝ} (hC : 0 ≤ C)
    (hBC : ∀ᵐ x ∂μ, ‖B x‖ ≤ C)
    {u v : ℕ → Lp F 2 μ} {u₀ v₀ : Lp F 2 μ}
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun j => ∫ x, φ (a j x) * ⟪B x (u j x), v j x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x, φ (b x) * ⟪B x (u₀ x), v₀ x⟫_ℝ ∂μ)) := by
  let T := fun j x => φ (a j x) • B x
  let S := fun x => φ (b x) • B x
  have hT (j : ℕ) : AEStronglyMeasurable (T j) μ :=
    (hφ.comp_aestronglyMeasurable (ha j)).smul hB
  have hS : AEStronglyMeasurable S μ := (hφ.comp_aestronglyMeasurable hb).smul hB
  have hTC (j : ℕ) : ∀ᵐ x ∂μ, ‖T j x‖ ≤ M*C := by
    filter_upwards [hBC] with x hx
    rw [show T j x = φ (a j x) • B x from rfl, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hφM _) hx (norm_nonneg _) hM
  have hSC : ∀ᵐ x ∂μ, ‖S x‖ ≤ M*C := by
    filter_upwards [hBC] with x hx
    rw [show S x = φ (b x) • B x from rfl, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hφM _) hx (norm_nonneg _) hM
  have hc : ∀ᵐ x ∂μ, Tendsto (fun j => T j x) atTop (𝓝 (S x)) := by
    filter_upwards [hab] with x hx
    exact ((hφ.continuousAt.tendsto.comp hx).smul tendsto_const_nhds)
  have he := tendsto_lpFiber T S hT hS (mul_nonneg hM hC) hTC hSC hc u u₀ hu
  have hei := he.inner (𝕜 := ℝ) hv
  have hEq (c : X → ℝ) (U : X → F →L[ℝ] F)
      (hU : AEStronglyMeasurable U μ) (hUC : ∀ᵐ x ∂μ, ‖U x‖ ≤ M*C)
      (hUc : ∀ x, U x = φ (c x) • B x) (f g : Lp F 2 μ) :
      ⟪lpFiber U hU (M*C) hUC f,g⟫_ℝ = ∫ x, φ (c x) * ⟪B x (f x),g x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [lpFiber_ae U hU (M*C) hUC f] with x hx
    rw [hx,hUc]
    change ⟪φ (c x) • B x (f x), g x⟫_ℝ = _
    rw [real_inner_smul_left]
  have hl (j : ℕ) := hEq (a j) (T j) (hT j) (hTC j) (fun _ => rfl) (u j) (v j)
  have hr := hEq b S hS hSC (fun _ => rfl) u₀ v₀
  rw [hr] at hei
  exact hei.congr hl

end YauGap.Moving
