module
public import R532.Gliding.ShortTimePositiveNorms

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

def shortPositiveFiniteOutputConstant (α s γ b T:ℝ):ℝ≥0∞:=
  ⨆f:{f:GlideSchwartz // f≠0},shortPositiveDifferenceFiniteNorm α T b f.val/eLpNorm (shortWeightedInput s γ f.val) 1 volume

theorem shortPositiveFiniteOutputConstant_bound (α s γ b T:ℝ)(hb:0<b)(f:GlideSchwartz):
    shortPositiveDifferenceFiniteNorm α T b f≤shortPositiveFiniteOutputConstant α s γ b T*eLpNorm (shortWeightedInput s γ f) 1 volume:=by
  by_cases hf:f=0
  · subst f
    have H:∀t:ℝ,glideObserve α t (0:GlideSchwartz)=0:=by
      intro t
      funext x
      unfold glideObserve glideWaveFourier
      rw [Real.fourierInv_eq']
      simp
    have E:∀x:ℝ,shortPositiveDifferenceMaximal α T 0 x=0:=by
      intro x
      unfold shortPositiveDifferenceMaximal shortDifferenceObserve
      simp only [H,Pi.zero_apply,zero_apply,sub_zero,norm_zero,ENNReal.ofReal_zero]
      exact iSup_eq_bot.mpr (fun _=>rfl)
    unfold shortPositiveDifferenceFiniteNorm
    simp only [E]
    rw [ENNReal.zero_rpow_of_pos hb,lintegral_zero,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hb)]
    exact zero_le
  · have hD:0<eLpNorm (shortWeightedInput s γ f) 1 volume:=by
      rw [eLpNorm_one_eq_lintegral_eNorm (shortWeightedInput s γ f).continuous.aestronglyMeasurable,←ofReal_integral_norm_eq_lintegral_eNorm (shortWeightedInput s γ f).integrable,←SchwartzMap.norm_toLp_one]
      exact ENNReal.ofReal_pos.mpr (shortWeightedInput_nonzero hf)
    have hDtop:eLpNorm (shortWeightedInput s γ f) 1 volume≠∞:=
      (shortWeightedInput s γ f).memLp 1 one_ne_zero |>.eLpNorm_lt_top.ne
    have H:shortPositiveDifferenceFiniteNorm α T b f/eLpNorm (shortWeightedInput s γ f) 1 volume≤shortPositiveFiniteOutputConstant α s γ b T:=
      le_iSup (fun f:{f:GlideSchwartz // f≠0}=>shortPositiveDifferenceFiniteNorm α T b f.val/eLpNorm (shortWeightedInput s γ f.val) 1 volume) ⟨f,hf⟩
    exact (ENNReal.div_le_iff hD.ne' hDtop).mp H

theorem shortPositiveFiniteOutput_lower_kernel {α s γ b T t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hb:0<b)
    (ht:|t| ≤1)(htT:0<t ∧ t≤T)(R:ℝ):
    (∫⁻ r in Ioc (0:ℝ) R,‖actualFractionalKernel α s γ 0 0 t r-actualFractionalKernel α s γ 0 0 0 r‖ₑ^b)^(1/b)
      ≤shortPositiveFiniteOutputConstant α s γ b T*ENNReal.ofReal shortCutoffTestL1:=by
  let f:=fun n:ℕ=>shortFiniteCutoffTest s γ ((n:ℝ)+1) (by positivity)
  let V:=fun n:ℕ=>fun x:ℝ=>‖shortDifferenceObserve α t (f n) x‖ₑ^b
  let μ:Measure ℝ:=volume.restrict (Ioc 0 R)
  let J:=fun x:ℝ=>‖actualFractionalKernel α s γ 0 0 t x-actualFractionalKernel α s γ 0 0 0 x‖ₑ^b
  let C:=shortPositiveFiniteOutputConstant α s γ b T*ENNReal.ofReal shortCutoffTestL1
  have hV:∀n,Measurable (V n):=by
    intro n
    exact (((glideObserve_continuous α t (f n)).sub (f n).continuous).measurable.eNorm).pow_const _
  have hLim:∀ᵐ x∂μ, Tendsto (fun n=>V n x) atTop (𝓝 (J x)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    have H:=shortFiniteCutoffTest_limit (γ:=γ) hα hα1 hs ht hx.1.ne'
    exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (continuous_eNorm.continuousAt.tendsto.comp H)
  have hJ:(∫⁻ x,J x ∂μ)≤liminf (fun n=>∫⁻ x,V n x ∂μ) atTop:=by
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le hV)
    apply lintegral_congr_ae
    filter_upwards [hLim] with x h
    exact h.liminf_eq.symm
  have hB (n:ℕ):(∫⁻ x,V n x ∂μ)≤C^b:=by
    have H:∀x,V n x≤shortPositiveDifferenceMaximal α T (f n) x^b:=by
      intro x
      apply ENNReal.rpow_le_rpow _ hb.le
      unfold shortPositiveDifferenceMaximal
      rw [←ofReal_norm]
      exact le_iSup (fun u:{u:ℝ // 0<u ∧ u≤T}=>ENNReal.ofReal ‖shortDifferenceObserve α u.val (f n) x‖) ⟨t,htT⟩
    refine (lintegral_mono H).trans ?_
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    have HB:=shortPositiveFiniteOutputConstant_bound α s γ b T hb (f n)
    have HN:eLpNorm (shortWeightedInput s γ (f n)) 1 volume=ENNReal.ofReal shortCutoffTestL1:=shortFiniteCutoffTest_norm s γ _ _
    rw [HN] at HB
    have HH:=ENNReal.rpow_le_rpow HB hb.le
    unfold shortPositiveDifferenceFiniteNorm at HH
    rw [←ENNReal.rpow_mul,one_div_mul_cancel hb.ne',ENNReal.rpow_one] at HH
    exact HH
  have hB':liminf (fun n=>∫⁻ x,V n x ∂μ) atTop≤C^b:=by
    rw [Filter.liminf_eq_iSup_iInf_of_nat]
    exact iSup_le (fun n=> (iInf_le_of_le n (iInf_le_of_le le_rfl (hB n))))
  have HH:=ENNReal.rpow_le_rpow (hJ.trans hB') (by positivity:0≤1/b)
  rw [←ENNReal.rpow_mul,show b*(1/b)=1 by field_simp,ENNReal.rpow_one] at HH
  exact HH

theorem shortPositiveFiniteOutput_lower_average {α s γ b A:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(hb:1≤b)
    (hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(hA:1≤A)(R:ℝ):
    (∫⁻ r in Ioc (0:ℝ) R,‖shortAvgDiffKernel α s γ A r‖ₑ^b)^(1/b)
      ≤shortPositiveFiniteOutputConstant α s γ b (A^(-α))*ENNReal.ofReal shortCutoffTestL1:=by
  have hb0:0<b:=zero_lt_one.trans_le hb
  let f:=fun n:ℕ=>shortFiniteCutoffTest s γ ((n:ℝ)+1) (by positivity)
  let V:=fun n:ℕ=>fun x:ℝ=>‖shortAvgObserve α A (f n) x‖ₑ^b
  let μ:Measure ℝ:=volume.restrict (Ioc 0 R)
  let J:=fun x:ℝ=>‖shortAvgDiffKernel α s γ A x‖ₑ^b
  let C:=shortPositiveFiniteOutputConstant α s γ b (A^(-α))*ENNReal.ofReal shortCutoffTestL1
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
    have H:∀x,V n x≤shortPositiveDifferenceMaximal α (A^(-α)) (f n) x^b:=by
      intro x
      exact ENNReal.rpow_le_rpow (shortPositiveAvgObserve_le_maximal (zero_lt_one.trans_le hA) (f n) x) hb0.le
    refine (lintegral_mono H).trans ?_
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    have HB:=shortPositiveFiniteOutputConstant_bound α s γ b (A^(-α)) hb0 (f n)
    have HN:eLpNorm (shortWeightedInput s γ (f n)) 1 volume=ENNReal.ofReal shortCutoffTestL1:=shortFiniteCutoffTest_norm s γ _ _
    rw [HN] at HB
    have HH:=ENNReal.rpow_le_rpow HB hb0.le
    unfold shortPositiveDifferenceFiniteNorm at HH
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
