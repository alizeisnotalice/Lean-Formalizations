module
public import Gap.Endpoint.SelectedResponseBudgets
public import Gap.Core.Transfer.Young

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff Topology

/-- The exact corrected tensor appearing in M:27 (not the joint
normal-defect sum) has vanishing normalized true round volume mass. -/
theorem recovery_selected_corrected_mass_zero (I : ℕ→Input) {C : ℝ}
    (r : CommonTestResponses I C) :
    Tendsto (fun i=>∫⁻ x,ENNReal.ofReal ((r.s i)⁻¹*hsSq (correctedTensor (I i).ρ (I i).A (r.s i) (r.a i) (r.b i) x)) ∂round (I i).dim) atTop (𝓝 0) := by
  let A i := (r.s i)⁻¹*(∫ x,hsSq (correctedTensor (I i).ρ (I i).A (r.s i) (r.a i) (r.b i) x) ∂round (I i).dim)
  have hA (i : ℕ) : 0≤A i := mul_nonneg (inv_nonneg.mpr (r.scale_pos i).le) (integral_nonneg fun _=>sq_nonneg _)
  have hJ := (selected_response_corrected_tendsto I r).2.1
  have hZ : Tendsto A atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ hA
    intro i
    have hn : 0<(I i).dim := zero_lt_two.trans_le (I i).dim_ge
    unfold A
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (normalDefect_nonneg hn (I i).pair (r.b i))) (r.scale_pos i).le
  have he (i : ℕ) : (∫⁻ x,ENNReal.ofReal ((r.s i)⁻¹*hsSq (correctedTensor (I i).ρ (I i).A (r.s i) (r.a i) (r.b i) x)) ∂round (I i).dim) = ENNReal.ofReal (A i) := by
    have hC := Transfer.cont_tensE (Transfer.cont_corr (s:=r.s i) (I i).pair (r.smooth i).2.1 (r.smooth i).2.2.1)
    have hI : Integrable (fun x=>(r.s i)⁻¹*hsSq (correctedTensor (I i).ρ (I i).A (r.s i) (r.a i) (r.b i) x)) (round (I i).dim) :=
      (round_integrable_of_continuous hC).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x=>mul_nonneg (inv_nonneg.mpr (r.scale_pos i).le) (sq_nonneg _)),
      integral_const_mul]
  simp_rw [he]
  simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hZ

end YauGap.Recovery
