module
public import Gap.Core.Comparison.LogTime
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Comparison Endpoint
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

/-- Exact logarithmic-time integral of the omitted high-source square. -/
theorem logTime_square_integral {T:ℝ}(hT:0<T):
    (∫⁻t,ENNReal.ofReal (t^2)∂logTime T)=ENNReal.ofReal (T^2/2):=by
  unfold logTime
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_id.inv.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀' hm.aemeasurable]
  · change (∫⁻t in Ioc 0 T,ENNReal.ofReal t⁻¹ * ENNReal.ofReal (t^2)) = _

    have he:(fun t:ℝ=>ENNReal.ofReal t⁻¹*ENNReal.ofReal (t^2))=ᵐ[volume.restrict (Ioc 0 T)] fun t=>ENNReal.ofReal t:=by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 T))] with t ht
      rw [←ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le)]
      congr 1
      field_simp [ht.1.ne']
    rw [lintegral_congr_ae he]
    have hI:IntegrableOn (fun t:ℝ=>t) (Ioc 0 T):=(intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (continuous_id.intervalIntegrable 0 T)
    rw [←ofReal_integral_eq_lintegral_ofReal hI ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx=>hx.1.le)]
    rw [←intervalIntegral.integral_of_le hT.le,integral_id]
    norm_num
  · exact (measurable_id.pow_const 2).ennreal_ofReal.aemeasurable

end YauGap.Recovery
