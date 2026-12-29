module
public import R532.ActualDiagonalLowStrong
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform
open scoped Classical ENNReal NNReal Topology BigOperators FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

-- Nonnegative integrable bounded convolution envelope. This proves L^p→L^{2p}
-- directly by weighted Jensen, a uniform pointwise bound, and Fubini.
theorem otherEdge_bounded_envelope_double {p:ℝ}(hp:1<p)
    (E:ℝ→ℝ)(hE:Measurable E)(hEI:Integrable E)(hEn:∀x,0≤E x)(M:ℝ)(hM:0≤M)(hEM:∀x,E x≤M):
    ∃C≥0,∀(F:ℝ→ℝ≥0∞)(hF:Measurable F)(G:ℝ→ℂ)(hG:Measurable G),
      (∀x,‖G x‖ₑ≤∫⁻y,ENNReal.ofReal (E (x-y))*F y)→
      (∫⁻x,‖G x‖ₑ^(2*p))≤ENNReal.ofReal C*(∫⁻y,F y^p)^2:=by
  let k:=fun x=>ENNReal.ofReal (E x)
  let A:=∫x,E x
  have hA:0≤A:=integral_nonneg hEn
  have hka:(∫⁻x,k x)=ENNReal.ofReal A:=(ofReal_integral_eq_lintegral_ofReal hEI (ae_of_all _ hEn)).symm
  refine ⟨(A^(p-1)*M)*A^p,by positivity,?_⟩
  intro F hF G hG hpnt
  have hk:Measurable k:=hE.ennreal_ofReal
  have hWeight(x:ℝ):Measurable (fun y=>k (x-y)):=hk.comp (measurable_const.sub measurable_id)
  have hTrans(x:ℝ):(∫⁻y,k (x-y))=ENNReal.ofReal A:=by
    rw[←hka];exact ((volume:Measure ℝ).measurePreserving_sub_left x).lintegral_comp hk
  let H:=fun x=>∫⁻y,k (x-y)*(F y)^p
  let U:=∫⁻y,F y^p
  have hH:Measurable H:=Measurable.lintegral_prod_right' (ν:=volume)
    ((hk.comp (by fun_prop:Measurable (fun z:ℝ×ℝ=>z.1-z.2))).mul ((hF.pow_const p).comp measurable_snd))
  have hpow(x:ℝ):‖G x‖ₑ^p≤(ENNReal.ofReal A)^(p-1)*H x:=
    (ENNReal.rpow_le_rpow (hpnt x) (by linarith)).trans (by
      simpa only[hTrans] using R532.CFJLZSelection.weighted_lintegral_power volume (hWeight x) hF hp)
  have hHrow(x:ℝ):H x≤ENNReal.ofReal M*U:=by
    rw[←lintegral_const_mul _ (hF.pow_const p)]
    exact lintegral_mono fun y=>mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hEM (x-y))) (by positivity)
  have hP(x:ℝ):‖G x‖ₑ^p≤(ENNReal.ofReal A)^(p-1)*ENNReal.ofReal M*U:=
    (hpow x).trans ((mul_le_mul_right (hHrow x) _).trans_eq (by ring))
  have hRow:(∫⁻x,H x)=ENNReal.ofReal A*U:=by
    unfold H U
    rw[lintegral_lintegral_swap ((hk.comp (by fun_prop:Measurable (fun z:ℝ×ℝ=>z.1-z.2))).mul ((hF.pow_const p).comp measurable_snd)).aemeasurable]
    have HE:∀y,(∫⁻x,k (x-y)*(F y)^p)=ENNReal.ofReal A*(F y)^p:=by
      intro y
      have hh:Measurable (fun x:ℝ=>k (x-y)):=hk.comp (measurable_id.sub_const _)
      rw[lintegral_mul_const _ hh,←hka]
      have ht:MeasurePreserving (fun x:ℝ=>x-y) volume volume:=by
        simpa [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure ℝ) (-y)
      rw[ht.lintegral_comp hk]
    simp_rw[HE]
    exact lintegral_const_mul _ (hF.pow_const p)
  have hPoint(x:ℝ):‖G x‖ₑ^(2*p)≤((ENNReal.ofReal A)^(p-1)*ENNReal.ofReal M*U)*((ENNReal.ofReal A)^(p-1)*H x):=by
    rw[show 2*p=p+p by ring,ENNReal.rpow_add_of_nonneg _ _ (by linarith : 0≤p) (by linarith : 0≤p)]
    exact mul_le_mul' (hP x) (hpow x)
  refine (lintegral_mono hPoint).trans_eq ?_
  rw[lintegral_const_mul'' _ (((hH.const_mul _)).aemeasurable),lintegral_const_mul'' _ hH.aemeasurable,hRow]
  have he:(ENNReal.ofReal A)^(p-1)*ENNReal.ofReal A=(ENNReal.ofReal A)^p:=by
    calc
      _=(ENNReal.ofReal A)^(p-1)*(ENNReal.ofReal A)^(1:ℝ):=by rw[ENNReal.rpow_one]
      _=(ENNReal.ofReal A)^(p-1+1):=(ENNReal.rpow_add_of_nonneg _ _ (by linarith:0≤p-1) (by norm_num:0≤(1:ℝ))).symm
      _=_:=by ring_nf
  rw[ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (Real.rpow_nonneg hA _),
    ←ENNReal.ofReal_rpow_of_nonneg hA (by linarith : 0≤p-1),←ENNReal.ofReal_rpow_of_nonneg hA (by linarith : 0≤p),←he,pow_two]
  ring
end
end R532
