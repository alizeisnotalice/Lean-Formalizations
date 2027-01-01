module
public import Gap.Core.Comparison.LogTime

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Endpoint Comparison
open scoped ENNReal

/-- Transfer the actual weak dual integrals on logarithmic coordinates
back to the physical dt/t measure, with no exceptional endpoint. -/
theorem logTime_log_composition {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Iic (Real.log T)))) :
    Integrable (f ∘ Real.log) (logTime T) ∧
      (∫ t,f (Real.log t) ∂logTime T) = ∫ r in Iic (Real.log T),f r := by
  rw [logTime_map hT]
  constructor
  · apply Real.isOpenEmbedding_exp.measurableEmbedding.integrable_map_iff.mpr
    rw [show (f ∘ Real.log) ∘ Real.exp = f from funext fun r => by simp]; exact hf
  · rw [Real.isOpenEmbedding_exp.measurableEmbedding.integral_map]
    simp only [Real.log_exp]

end YauGap.Recovery
