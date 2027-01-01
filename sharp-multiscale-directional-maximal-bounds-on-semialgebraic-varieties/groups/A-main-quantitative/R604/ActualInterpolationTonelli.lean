module
public import R604.ActualInterpolationPowerKernels
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_interp_tonelli_high {X:Type*}[MeasurableSpace X](μ:Measure X)[SFinite μ]
    {f:X→ℂ}(hf:Measurable f){p L:ℝ}(hp:1<p)(hL:0<L):
    (∫⁻t in Ioi 0,ENNReal.ofReal (t^(p-2))*(∫⁻x,ENNReal.ofReal ‖interpolationHigh f (L*t) x‖∂μ))=
      ENNReal.ofReal (L^(1-p)/(p-1))*(∫⁻x,ENNReal.ofReal (‖f x‖^p)∂μ):=by
  let F:ℝ×X→ℝ≥0∞:=fun q=>if L*q.1<‖f q.2‖ then
    ENNReal.ofReal (q.1^(p-2))*ENNReal.ofReal ‖f q.2‖ else 0
  have hF:Measurable F:=Measurable.ite (measurableSet_lt (measurable_const.mul measurable_fst) (hf.comp measurable_snd).norm)
    ((measurable_fst.pow_const _).ennreal_ofReal.mul (hf.comp measurable_snd).norm.ennreal_ofReal) measurable_const
  have hInner:∀t:ℝ,ENNReal.ofReal (t^(p-2))*(∫⁻x,ENNReal.ofReal ‖interpolationHigh f (L*t) x‖∂μ)=∫⁻x,F (t,x)∂μ:=by
    intro t
    rw [←lintegral_const_mul _ ((interpolationHigh_measurable hf (L*t)).norm.ennreal_ofReal)]
    apply lintegral_congr
    intro x;unfold F interpolationHigh
    by_cases h:L*t<‖f x‖ <;> simp [h]
  simp_rw [hInner]
  rw [←lintegral_prod _ hF.aemeasurable,lintegral_prod_symm' F hF]
  have hCalc:∀x:X,(∫⁻t in Ioi 0,F (t,x))=ENNReal.ofReal (L^(1-p)/(p-1))*ENNReal.ofReal (‖f x‖^p):=by
    intro x
    let A:=‖f x‖/L
    have hA:0≤A:=div_nonneg (norm_nonneg _) hL.le
    have hEq:(∫⁻t in Ioi 0,F (t,x))=
        ∫⁻t in Ioo 0 A,ENNReal.ofReal (t^(p-2))*ENNReal.ofReal ‖f x‖:=by
      have hRestr:(volume.restrict (Ioi (0:ℝ))).restrict (Iio A)=volume.restrict (Ioo 0 A):=by
        rw [Measure.restrict_restrict measurableSet_Iio]
        congr 1;ext t;simp [and_comm]
      rw [←hRestr,←lintegral_indicator measurableSet_Iio]
      apply lintegral_congr
      intro t
      have H:t<A↔L*t<‖f x‖:=by dsimp [A];rw [lt_div_iff₀ hL,mul_comm]
      by_cases ht:t<A
      · simp [F,H.mp ht,indicator_of_mem (show t∈Iio A from ht)]
      · simp [F,show ¬L*t<‖f x‖ from fun hh=>ht (H.mpr hh),indicator_of_notMem (show t∉Iio A from ht)]
    rw [hEq,lintegral_mul_const _ (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-2))) from (measurable_id.pow_const _).ennreal_ofReal),actual_rpow_zero_to (by linarith) hA,←ENNReal.ofReal_mul]
    · rw [←ENNReal.ofReal_mul (by positivity)]
      apply congrArg ENNReal.ofReal
      dsimp [A]
      have hp':p-1>0:=by linarith
      rw [show p-2+1=p-1 by ring,Real.div_rpow (norm_nonneg _) hL.le]
      by_cases h0:‖f x‖=0
      · simp [h0,Real.zero_rpow (by linarith:p-1≠0),Real.zero_rpow (by linarith:p≠0)]
      · have hx:0<‖f x‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have Hx:‖f x‖^(p-1)*‖f x‖=‖f x‖^p:=by
          calc
            _=‖f x‖^(p-1)*‖f x‖^(1:ℝ):=congrArg (fun z:ℝ=>‖f x‖^(p-1)*z) (Real.rpow_one _).symm
            _=_:=by rw [←Real.rpow_add hx,show p-1+1=p by ring]
        rw [←Hx,
          show 1-p=-(p-1) by ring,Real.rpow_neg hL.le]
        ring
    · exact div_nonneg (Real.rpow_nonneg hA _) (by linarith)
  simp_rw [hCalc]
  rw [lintegral_const_mul _ (hf.norm.pow_const p).ennreal_ofReal]

theorem actual_interp_tonelli_low {X:Type*}[MeasurableSpace X](μ:Measure X)[SFinite μ]
    {f:X→ℂ}(hf:Measurable f){p L:ℝ}(hp:1<p)(hp2:p<2)(hL:0<L):
    (∫⁻t in Ioi 0,ENNReal.ofReal (t^(p-3))*(∫⁻x,ENNReal.ofReal (‖interpolationLow f (L*t) x‖^2)∂μ))=
      ENNReal.ofReal (L^(2-p)/(2-p))*(∫⁻x,ENNReal.ofReal (‖f x‖^p)∂μ):=by
  let F:ℝ×X→ℝ≥0∞:=fun q=>if L*q.1<‖f q.2‖ then 0 else
    ENNReal.ofReal (q.1^(p-3))*ENNReal.ofReal (‖f q.2‖^2)
  have hF:Measurable F:=Measurable.ite (measurableSet_lt (measurable_const.mul measurable_fst) (hf.comp measurable_snd).norm)
    measurable_const ((measurable_fst.pow_const _).ennreal_ofReal.mul ((hf.comp measurable_snd).norm.pow_const 2).ennreal_ofReal)
  have hInner:∀t:ℝ,ENNReal.ofReal (t^(p-3))*(∫⁻x,ENNReal.ofReal (‖interpolationLow f (L*t) x‖^2)∂μ)=∫⁻x,F (t,x)∂μ:=by
    intro t
    rw [←lintegral_const_mul _ ((interpolationLow_measurable hf (L*t)).norm.pow_const 2).ennreal_ofReal]
    apply lintegral_congr
    intro x;unfold F interpolationLow
    by_cases h:L*t<‖f x‖ <;> simp [h]
  simp_rw [hInner]
  rw [←lintegral_prod _ hF.aemeasurable,lintegral_prod_symm' F hF]
  have hCalc:∀x:X,(∫⁻t in Ioi 0,F (t,x))=ENNReal.ofReal (L^(2-p)/(2-p))*ENNReal.ofReal (‖f x‖^p):=by
    intro x
    by_cases h0:‖f x‖=0
    · have H:∀t:ℝ,F (t,x)=0:=by intro t;unfold F;split <;> simp [h0]
      simp [H,h0,Real.zero_rpow (by linarith:p≠0)]
    · let A:=‖f x‖/L
      have hx:0<‖f x‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hA:0<A:=div_pos hx hL
      have hEq:(∫⁻t in Ioi 0,F (t,x))=
          ∫⁻t in Ici A,ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (‖f x‖^2):=by
        have hSub:Ici A⊆Ioi (0:ℝ):=fun _ ht=>hA.trans_le ht
        rw [←show (volume.restrict (Ioi (0:ℝ))).restrict (Ici A)=volume.restrict (Ici A) from
          Measure.restrict_restrict_of_subset hSub,←lintegral_indicator measurableSet_Ici]
        apply lintegral_congr
        intro t
        have H:t<A↔L*t<‖f x‖:=by dsimp [A];rw [lt_div_iff₀ hL,mul_comm]
        by_cases ht:t<A
        · simp [F,H.mp ht,indicator_of_notMem (show t∉Ici A from not_le_of_gt ht)]
        · simp [F,show ¬L*t<‖f x‖ from fun hh=>ht (H.mpr hh),indicator_of_mem (show t∈Ici A from le_of_not_gt ht)]
      rw [hEq,lintegral_mul_const _ (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-3))) from (measurable_id.pow_const _).ennreal_ofReal),actual_rpow_tail (by linarith) hA,←ENNReal.ofReal_mul]
      · rw [←ENNReal.ofReal_mul (by positivity)]
        apply congrArg ENNReal.ofReal
        dsimp [A]
        rw [show p-3+1=p-2 by ring,Real.div_rpow (norm_nonneg _) hL.le,show 2-p=-(p-2) by ring,Real.rpow_neg hL.le]
        have H:‖f x‖^(p-2)*‖f x‖^2=‖f x‖^p:=by rw [←Real.rpow_two ‖f x‖,←Real.rpow_add hx,show p-2+2=p by ring]
        field_simp [(Real.rpow_pos_of_pos hL _).ne',show p-2≠0 by linarith]
        nlinarith [H]
      · rw [neg_div,←div_neg_eq_neg_div]
        exact div_nonneg (Real.rpow_nonneg hA.le _) (by linarith)
  simp_rw [hCalc]
  rw [lintegral_const_mul _ (hf.norm.pow_const p).ennreal_ofReal]
end
end R604
