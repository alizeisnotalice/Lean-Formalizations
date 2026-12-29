module
public import R532.ActualAnnularSmoothConvolution
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform SchwartzMap ComplexConjugate InnerProductSpace
noncomputable section

theorem weighted_lintegral_power {α:Type*}[MeasurableSpace α](μ:Measure α)
    {k f:α→ℝ≥0∞}(hk:Measurable k)(hf:Measurable f){p:ℝ}(hp:1<p):
    (∫⁻x,k x*f x∂μ)^p≤(∫⁻x,k x∂μ)^(p-1)*(∫⁻x,k x*(f x)^p∂μ):=by
  have hp0:0<p:=by linarith
  have hq:0≤1-1/p:=by rw[sub_nonneg,div_le_one hp0];linarith
  have hq':0≤1/p:=by positivity
  have h:=ENNReal.lintegral_mul_norm_pow_le (μ:=μ) hk.aemeasurable (hk.mul (hf.pow_const p)).aemeasurable
    hq hq' (show 1-1/p+1/p=1 by ring)
  have he:(fun x=>(k x)^(1-1/p)*(k x*(f x)^p)^(1/p))=fun x=>k x*f x:=by
    funext x
    rw[ENNReal.mul_rpow_of_nonneg _ _ hq',←ENNReal.rpow_mul,
      show p*(1/p)=1 by field_simp [hp0.ne'],ENNReal.rpow_one,←mul_assoc,
      ←ENNReal.rpow_add_of_nonneg _ _ hq hq',show 1-1/p+1/p=1 by ring,ENNReal.rpow_one]
  change (∫⁻x,(k x)^(1-1/p)*(k x*(f x)^p)^(1/p)∂μ)≤_ at h
  rw[he] at h
  have H:=ENNReal.rpow_le_rpow h hp0.le
  rw[ENNReal.mul_rpow_of_nonneg _ _ hp0.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show (1-1/p)*p=p-1 by field_simp [hp0.ne'],show (1/p)*p=1 by field_simp [hp0.ne'],
    ENNReal.rpow_one] at H
  exact H

theorem lineConvolution_young (K f:ℝ→ℂ)(hK:Measurable K)(hf:Measurable f){p:ℝ}(hp:1<p):
    (∫⁻x,‖∫y,K (x-y)*f y‖ₑ^p)≤(∫⁻x,‖K x‖ₑ)^p*(∫⁻x,‖f x‖ₑ^p):=by
  let k:ℝ→ℝ≥0∞:=fun x=>‖K x‖ₑ
  let F:ℝ→ℝ≥0∞:=fun x=>‖f x‖ₑ
  let A:=∫⁻x,k x
  have hk:Measurable k:=hK.enorm
  have hF:Measurable F:=hf.enorm
  have hkp(x:ℝ):Measurable (fun y=>k (x-y)):=hk.comp (by fun_prop)
  have htrans(x:ℝ):(∫⁻y,k (x-y))=A:=by
    exact ((volume:Measure ℝ).measurePreserving_sub_left x).lintegral_comp hk
  have hpoint(x:ℝ):‖∫y,K (x-y)*f y‖ₑ^p≤A^(p-1)*(∫⁻y,k (x-y)*(F y)^p):=by
    have H:=eNorm_integral_le_lintegral_eNorm (μ:=volume) (fun y=>K (x-y)*f y)
    simp only [enorm_mul] at H
    change ‖∫y,K (x-y)*f y‖ₑ≤∫⁻y,k (x-y)*F y at H
    exact (ENNReal.rpow_le_rpow H (by linarith:0≤p)).trans
      (by simpa only [htrans] using weighted_lintegral_power volume (hkp x) hF hp)
  calc
    _ ≤ ∫⁻x,A^(p-1)*(∫⁻y,k (x-y)*(F y)^p):=lintegral_mono hpoint
    _ = A^(p-1)*(∫⁻x,∫⁻y,k (x-y)*(F y)^p):=by
      apply lintegral_const_mul'';exact (Measurable.lintegral_prod_right' (ν:=volume) (by
        exact (hk.comp (by fun_prop:Measurable (fun z:ℝ×ℝ=>z.1-z.2))).mul ((hF.pow_const p).comp measurable_snd))).aemeasurable
    _ = A^(p-1)*(∫⁻y,∫⁻x,k (x-y)*(F y)^p):=by
      rw[lintegral_lintegral_swap ((hk.comp (by fun_prop:Measurable (fun z:ℝ×ℝ=>z.1-z.2))).mul ((hF.pow_const p).comp measurable_snd)).aemeasurable]
    _ = A^(p-1)*(∫⁻y,A*(F y)^p):=by
      congr 1
      apply lintegral_congr
      intro y
      have hel: (∫⁻x,k (x-y)*(F y)^p)=(∫⁻x,k (x-y))*(F y)^p:=lintegral_mul_const _ (hk.comp (by fun_prop:Measurable (fun x:ℝ=>x-y)))
      rw[hel]
      have ht:MeasurePreserving (fun x:ℝ=>x-y) volume volume:=by
        simpa [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure ℝ) (-y)
      exact congrArg (fun a=>a*(F y)^p) (ht.lintegral_comp hk)
    _ = A^(p-1)*(A*(∫⁻y,(F y)^p)):=congrArg (fun z=>A^(p-1)*z)
      (lintegral_const_mul A (hF.pow_const p))
    _ = _ :=by
      have he:A^(p-1)*A=A^p:=by
        calc
          _=A^(p-1)*A^(1:ℝ):=by rw[ENNReal.rpow_one]
          _=A^(p-1+1):=(ENNReal.rpow_add_of_nonneg _ _ (by linarith:0≤p-1) (by norm_num:0≤(1:ℝ))).symm
          _=A^p:=by ring_nf
      rw[←mul_assoc,he]

end
end R532.CFJLZSelection
