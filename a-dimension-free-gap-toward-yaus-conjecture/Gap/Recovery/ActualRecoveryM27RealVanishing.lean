module
public import Gap.Recovery.ActualRecoveryM27SelectedVanishing

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff Topology

theorem recovery_selected_corrected_real_zero (I : ℕ→Input) {C : ℝ}
    (r : CommonTestResponses I C) :
    Tendsto (fun i=>∫ x,(r.s i)⁻¹*hsSq (correctedTensor (I i).ρ (I i).A (r.s i) (r.a i) (r.b i) x) ∂round (I i).dim) atTop (𝓝 0) := by
  have hJ := (selected_response_corrected_tendsto I r).2.1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ
  · intro i
    exact integral_nonneg fun _=>mul_nonneg (inv_nonneg.mpr (r.scale_pos i).le) (sq_nonneg _)
  · intro i
    change (∫ x,(r.s i)⁻¹*hsSq (correctedTensor (I i).ρ (I i).A (r.s i) (r.a i) (r.b i) x) ∂round (I i).dim)≤_
    rw [integral_const_mul,← div_eq_inv_mul]
    have hn : 0<(I i).dim := zero_lt_two.trans_le (I i).dim_ge
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (normalDefect_nonneg hn (I i).pair (r.b i))) (r.scale_pos i).le

end YauGap.Recovery
