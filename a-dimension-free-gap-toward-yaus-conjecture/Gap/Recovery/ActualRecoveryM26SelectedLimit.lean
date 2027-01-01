module

public import Gap.Recovery.ActualRecoveryM26PhysicalBounds
public import Gap.Endpoint.SelectedResponseBudgets

@[expose] public noncomputable section
namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff Topology

/-- The signed-error global cost on the original selected responses tends
to zero, using the one global probability and its actual unit main mass. -/
theorem selected_recovery_M26_global_error_tendsto
    (I : ℕ → Input) {C : ℝ} (r : CommonTestResponses I C) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (4 * |r.a i x| * |r.b i x-r.a i x|)
      ∂weighted (I i).ρ) atTop (𝓝 0) := by
  let τ i := weighted (I i).ρ
  let a := r.a
  let b := r.b
  let d i := massSq (τ i) (a i - b i)
  have hNormDiff : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r.difference
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun i => le_add_of_nonneg_right ((I i).pair.2.2.1.energy_nonneg (a i - b i)))
  have hAsqrt : Tendsto (fun i => Real.sqrt (d i)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hNormDiff
  have hBound (i : ℕ) :
      (∫ x, |a i x| * |b i x-a i x| ∂τ i) ≤ Real.sqrt (d i) := by
    let _ : IsProbabilityMeasure (τ i) := (I i).pair.2.2.1.1
    have hτ := (I i).pair.2.2.1.2.1
    have ha : MemLp (a i) 2 (τ i) := memLp_roundSupport hτ (r.smooth i).2.1.continuous
    have hb : MemLp (b i) 2 (τ i) := memLp_roundSupport hτ (r.smooth i).2.2.1.continuous
    have H := integral_abs_mul_le_sqrt_mul_sqrt ha (hb.sub ha)
    have h₁ : (∫ x, (a i x) ^ 2 ∂τ i) = 1 := r.unit_mass i
    have h₂ : (∫ x, ((b i-a i) x) ^ 2 ∂τ i) = d i := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring
    rw [h₁,h₂,Real.sqrt_one,one_mul] at H
    simpa only [Pi.sub_apply] using H
  have hReal : Tendsto (fun i => ∫ x, 4 * |a i x| * |b i x - a i x| ∂τ i) atTop (𝓝 0) := by
    have hFour : Tendsto (fun i => 4*Real.sqrt (d i)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hAsqrt.const_mul 4
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFour
    · intro i
      exact integral_nonneg fun x => mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _)
    · intro i
      simp_rw [mul_assoc,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hBound i) (by norm_num)
  have hEq (i : ℕ) : (∫⁻ x, ENNReal.ofReal (4 * |a i x| * |b i x-a i x|) ∂τ i) =
      ENNReal.ofReal (∫ x, 4 * |a i x| * |b i x-a i x| ∂τ i) := by
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact (I i).pair.2.2.1.integrable
        (((r.smooth i).2.1.continuous.abs.const_mul 4).mul
          ((r.smooth i).2.2.1.continuous.sub (r.smooth i).2.1.continuous).abs)
    · exact ae_of_all _ fun x => mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _)
  change Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (4 * |a i x| * |b i x-a i x|) ∂τ i) atTop (𝓝 0)
  simp_rw [hEq]
  simpa only [ENNReal.ofReal_zero,Function.comp_def] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hReal

end YauGap.Recovery
