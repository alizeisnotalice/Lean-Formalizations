module

public import Gap.Moving.StressHeatPrimitive

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Fixed-input bounds that justify zero-time differentiation and
approximation of a bounded positive physical heat source. -/
theorem stressHeatApply_bounded_positive (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {f : Amb n → ℝ} (hFi : Integrable f (weighted ρ))
    {M : ℝ} (hM : 0 ≤ M) (hF₀ : 0 ≤ᵐ[weighted ρ] f)
    (hF₁ : ∀ᵐ y ∂weighted ρ, f y ≤ M)
    {l : ℝ} (hl : 0 < l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := stressHeatApply (weighted ρ) f
    0 ≤ H l x ∧ H l x ≤ M*p.upper ∧
      ‖gradS (H l) x‖ ≤ (M*p.upper)/Real.sqrt l := by
  let τ := weighted ρ
  let μ := τ.withDensity fun y => ENNReal.ofReal (f y)
  let C := M*p.upper
  let H := stressHeatApply τ f
  have hC : 0 ≤ C := mul_nonneg hM ((p.lower_pos.le.trans (p.lower_le x hx)).trans (p.le_upper x hx))
  have hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  have hLe : μ ≤ ENNReal.ofReal M • τ := by
    rw [← withDensity_const]
    exact withDensity_mono (hF₁.mono fun _ hy => ENNReal.ofReal_le_ofReal hy)
  have hDom : μ ≤ ENNReal.ofReal C • round n := by
    refine hLe.trans ?_
    rw [show C = M*p.upper from rfl,ENNReal.ofReal_mul hM,mul_smul]
    gcongr
    exact p.weighted_le
  let : IsFiniteMeasure (ENNReal.ofReal C • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hDom
  have he (r : ℝ) : measureHeat μ r = H r := funext fun z =>
    measureHeat_withDensity_real hFi.aestronglyMeasurable.aemeasurable hF₀ r z
  refine ⟨stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1 hF₀,?_,?_⟩
  · change H l x ≤ C
    rw [← he]
    exact measureHeat_le_of_le_smul_round hn hC hDom hl hx
  · have hB (r : ℝ) (hr : 0 < r) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
        measureHeat μ r y ≤ C := measureHeat_le_of_le_smul_round hn hC hDom hr hy
    have hh := measureHeat_gradient_variance hn hμ hl hx (hB (l/2) (half_pos hl))
    have h : l*‖gradS (measureHeat μ l) x‖^2 ≤ C^2 := hh.trans ((mul_le_mul_of_nonneg_left (hB l hl x hx) hC).trans_eq (by ring))
    rw [he] at h
    apply (le_div_iff₀ (Real.sqrt_pos.2 hl)).mpr
    apply (sq_le_sq₀ (by positivity) hC).mp
    rw [mul_pow,Real.sq_sqrt hl.le,mul_comm]
    exact h

end YauGap.Moving
