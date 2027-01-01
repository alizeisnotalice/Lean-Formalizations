module
public import Gap.Recovery.ActualRecoveryM26SelectedLimit

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff Topology

theorem recovery_selected_local_error_real_zero (I : ℕ→Input) {C : ℝ}
    (r : CommonTestResponses I C) :
    Tendsto (fun i=>∫ x,4* |r.a i x| * |r.b i x-r.a i x| ∂weighted (I i).ρ) atTop (𝓝 0) := by
  have h := selected_recovery_M26_global_error_tendsto I r
  have he (i : ℕ) : (∫⁻ x,ENNReal.ofReal (4* |r.a i x| * |r.b i x-r.a i x|) ∂weighted (I i).ρ).toReal=
      ∫ x,4* |r.a i x| * |r.b i x-r.a i x| ∂weighted (I i).ρ := by
    have hInt : Integrable (fun x=>4* |r.a i x| * |r.b i x-r.a i x|) (weighted (I i).ρ) :=
      (I i).pair.2.2.1.integrable (((r.smooth i).2.1.continuous.abs.const_mul 4).mul
        ((r.smooth i).2.2.1.continuous.sub (r.smooth i).2.1.continuous).abs)
    have hP : ∀ᵐ x ∂weighted (I i).ρ,0≤4* |r.a i x| * |r.b i x-r.a i x| :=
      ae_of_all _ fun _=>by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hP,ENNReal.toReal_ofReal (integral_nonneg_of_ae hP)]
  have hReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  simpa only [Function.comp_def,ENNReal.toReal_zero,he] using hReal

end YauGap.Recovery
