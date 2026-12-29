module
public import R532.ActualDiagonalLowConvolution
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform SchwartzMap ContDiff BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem diagonalLow_strong {α s p:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hp:1<p):
    ∃D≥0,∀T:ℝ→ℝ,(∀x,|T x|≤1)→∀g:LinePacket,
      (∫⁻x,‖diagonalLowOutput α s T g x‖ₑ^p)≤ENNReal.ofReal (D*(∫x,‖g x‖^p)):=by
  obtain ⟨E,hE,hEI,hEn,hEK⟩:=diagonalLowKernel_envelope hα hα1 hs
  let k:=fun x=>ENNReal.ofReal (E x)
  let A:=∫x,E x
  have hA:0≤A:=integral_nonneg hEn
  have hka:(∫⁻x,k x)=ENNReal.ofReal A:=(ofReal_integral_eq_lintegral_ofReal hEI (ae_of_all _ hEn)).symm
  have hp0:0<p:=by linarith
  refine ⟨A^p,Real.rpow_nonneg hA _,?_⟩
  intro T hTb g
  let F:=fun y=>‖g y‖ₑ
  have hk:Measurable k:=hE.ennreal_ofReal
  have hF:Measurable F:=g.continuous.measurable.eNorm
  have hpoint(x:ℝ):‖diagonalLowOutput α s T g x‖ₑ≤∫⁻y,k (x-y)*F y:=by
    rw[diagonalLowOutput_convolution]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y=>?_ )
    rw[eNorm_mul,←ofReal_norm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hEK (T x) (hTb x) (x-y))) _
  have hWeight(x:ℝ):Measurable (fun y=>k (x-y)):=hk.comp (measurable_const.sub measurable_id)
  have hTrans(x:ℝ):(∫⁻y,k (x-y))=ENNReal.ofReal A:=by
    rw[←hka];exact ((volume:Measure ℝ).measurePreserving_sub_left x).lintegral_comp hk
  have hpow(x:ℝ):‖diagonalLowOutput α s T g x‖ₑ^p≤(ENNReal.ofReal A)^(p-1)*(∫⁻y,k (x-y)*(F y)^p):=
    (ENNReal.rpow_le_rpow (hpoint x) hp0.le).trans (by
      simpa only[hTrans] using weighted_lintegral_power volume (hWeight x) hF hp)
  calc
    _≤∫⁻x,(ENNReal.ofReal A)^(p-1)*(∫⁻y,k (x-y)*(F y)^p):=lintegral_mono hpow
    _=(ENNReal.ofReal A)^(p-1)*(∫⁻x,∫⁻y,k (x-y)*(F y)^p):=by
      apply lintegral_const_mul''
      exact (Measurable.lintegral_prod_right' (ν:=volume) (by
        exact (hk.comp (by fun_prop:Measurable (fun z:ℝ×ℝ=>z.1-z.2))).mul ((hF.pow_const p).comp measurable_snd))).aemeasurable
    _=(ENNReal.ofReal A)^(p-1)*(∫⁻y,∫⁻x,k (x-y)*(F y)^p):=by
      rw[lintegral_lintegral_swap ((hk.comp (by fun_prop:Measurable (fun z:ℝ×ℝ=>z.1-z.2))).mul ((hF.pow_const p).comp measurable_snd)).aemeasurable]
    _=(ENNReal.ofReal A)^(p-1)*(∫⁻y,ENNReal.ofReal A*(F y)^p):=by
      congr 1
      apply lintegral_congr
      intro y
      have hh:Measurable (fun x:ℝ=>k (x-y)):=hk.comp (measurable_id.sub_const _)
      rw[lintegral_mul_const _ hh,←hka]
      have ht:MeasurePreserving (fun x:ℝ=>x-y) volume volume:=by
        simpa [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure ℝ) (-y)
      rw[ht.lintegral_comp hk]
    _=(ENNReal.ofReal A)^(p-1)*(ENNReal.ofReal A*(∫⁻y,(F y)^p)):=congrArg (fun z=>ENNReal.ofReal A^(p-1)*z)
      (lintegral_const_mul _ (hF.pow_const p))
    _=_:=by
      have he:(ENNReal.ofReal A)^(p-1)*ENNReal.ofReal A=(ENNReal.ofReal A)^p:=by
        calc
          _=(ENNReal.ofReal A)^(p-1)*(ENNReal.ofReal A)^(1:ℝ):=by rw[ENNReal.rpow_one]
          _=(ENNReal.ofReal A)^(p-1+1):=(ENNReal.rpow_add_of_nonneg _ _ (by linarith:0≤p-1) (by norm_num:0≤(1:ℝ))).symm
          _=_:=by ring_nf
      rw[←mul_assoc,he,diagonalPacket_lintegral g hp0,ENNReal.ofReal_rpow_of_nonneg hA hp0.le,←ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]
end
end R532
