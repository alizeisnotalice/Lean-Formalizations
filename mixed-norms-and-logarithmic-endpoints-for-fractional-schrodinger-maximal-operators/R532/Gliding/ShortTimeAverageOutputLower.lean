module
public import R532.Gliding.ShortTimeAverageTest

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortFiniteOutput_lower_average {α s γ b A:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(hb:1≤b)
    (hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(hA:1≤A)(R:ℝ):
    (∫⁻ r in Ioc (0:ℝ) R,‖shortAvgDiffKernel α s γ A r‖ₑ^b)^(1/b)
      ≤shortFiniteOutputConstant α s γ b (A^(-α))*ENNReal.ofReal shortCutoffTestL1:=by
  have hb0:0<b:=zero_lt_one.trans_le hb
  let f:=fun n:ℕ=>shortFiniteCutoffTest s γ ((n:ℝ)+1) (by positivity)
  let V:=fun n:ℕ=>fun x:ℝ=>‖shortAvgObserve α A (f n) x‖ₑ^b
  let μ:Measure ℝ:=volume.restrict (Ioc 0 R)
  let J:=fun x:ℝ=>‖shortAvgDiffKernel α s γ A x‖ₑ^b
  let C:=shortFiniteOutputConstant α s γ b (A^(-α))*ENNReal.ofReal shortCutoffTestL1
  have hV:∀n,Measurable (V n):=by
    intro n
    exact (shortAvgObserve_measurable hα hα1 hs hs1 hb hγ hκ hA (f n)).eNorm.pow_const _
  have hLim:∀ᵐ x∂μ, Tendsto (fun n=>V n x) atTop (𝓝 (J x)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    have H:=shortAvgCutoffTest_limit (γ:=γ) hα hα1 hs hs1 hA hx.1.ne'
    exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (continuous_eNorm.continuousAt.tendsto.comp H)
  have hJ:(∫⁻ x,J x ∂μ)≤liminf (fun n=>∫⁻ x,V n x ∂μ) atTop:=by
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le hV)
    apply lintegral_congr_ae
    filter_upwards [hLim] with x h
    exact h.liminf_eq.symm
  have hB (n:ℕ):(∫⁻ x,V n x ∂μ)≤C^b:=by
    have H:∀x,V n x≤shortDifferenceMaximal α (A^(-α)) (f n) x^b:=by
      intro x
      exact ENNReal.rpow_le_rpow (shortAvgObserve_le_maximal (zero_lt_one.trans_le hA) (f n) x) hb0.le
    refine (lintegral_mono H).trans ?_
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    have HB:=shortFiniteOutputConstant_bound α s γ b (A^(-α)) hb0 (f n)
    have HN:eLpNorm (shortWeightedInput s γ (f n)) 1 volume=ENNReal.ofReal shortCutoffTestL1:=shortFiniteCutoffTest_norm s γ _ _
    rw [HN] at HB
    have HH:=ENNReal.rpow_le_rpow HB hb0.le
    unfold shortDifferenceFiniteNorm at HH
    rw [←ENNReal.rpow_mul,one_div_mul_cancel hb0.ne',ENNReal.rpow_one] at HH
    exact HH
  have hB':liminf (fun n=>∫⁻ x,V n x ∂μ) atTop≤C^b:=by
    rw [Filter.liminf_eq_iSup_iInf_of_nat]
    exact iSup_le (fun n=> (iInf_le_of_le n (iInf_le_of_le le_rfl (hB n))))
  have HH:=ENNReal.rpow_le_rpow (hJ.trans hB') (by positivity:0≤1/b)
  rw [←ENNReal.rpow_mul,show b*(1/b)=1 by field_simp,ENNReal.rpow_one] at HH
  exact HH


end
end R532
