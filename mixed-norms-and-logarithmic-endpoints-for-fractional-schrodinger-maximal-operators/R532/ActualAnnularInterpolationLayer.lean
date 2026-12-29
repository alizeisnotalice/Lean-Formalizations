module
public import R532.ActualAnnularTailMoments

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section

/-- Actual distribution integration, with both endpoint cutoffs at the
same amplitude and the correct strict exponent inequalities. -/
theorem distribution_interpolation {α β:Type*}[MeasurableSpace α][MeasurableSpace β]
    (μ:Measure α)[SFinite μ](ν:Measure β)
    {f:α→ℂ}{g:β→ℂ}(hf:Measurable f)(hg:Measurable g){p q r:ℝ}
    (hq:0<q)(hqp:q<p)(hpr:p<r)(A B:ℝ≥0∞)
    (hTail:∀t>0,ν {x|t<‖g x‖}≤A*ENNReal.ofReal (t^(-q))*highPower μ f q t +
      B*ENNReal.ofReal (t^(-r))*lowPower μ f r t):
    (∫⁻x,‖g x‖ₑ^p∂ν)≤
      (ENNReal.ofReal p*A*ENNReal.ofReal (1/(p-q))+
        ENNReal.ofReal p*B*ENNReal.ofReal (1/(r-p)))*(∫⁻x,‖f x‖ₑ^p∂μ):=by
  have hp:0<p:=hq.trans hqp
  rw[layercake_power_actual ν hg hp]
  have hm(t:ℝ)(ht:0<t)(v:ℝ)(C L:ℝ≥0∞):
      (C*ENNReal.ofReal (t^(-v))*L)*ENNReal.ofReal (p*t^(p-1))=
      (ENNReal.ofReal p*C)*(ENNReal.ofReal (t^(p-v-1))*L):=by
    rw[ENNReal.ofReal_mul hp.le]
    -- rearrange before combining the powers
    have hpow:ENNReal.ofReal (t^(-v))*ENNReal.ofReal (t^(p-1))=
        ENNReal.ofReal (t^(p-v-1)):=by
      rw[←ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),←Real.rpow_add ht]
      congr 2;ring
    calc
      _=(ENNReal.ofReal p*C)*((ENNReal.ofReal (t^(-v))*ENNReal.ofReal (t^(p-1)))*L):=by
        simp only [mul_assoc,mul_left_comm,mul_comm]
      _=_:=by rw[hpow]
  have hAux:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)),
      ν {x|t<‖g x‖}*ENNReal.ofReal (p*t^(p-1))≤
       (ENNReal.ofReal p*A)*(ENNReal.ofReal (t^(p-q-1))*highPower μ f q t)+
       (ENNReal.ofReal p*B)*(ENNReal.ofReal (t^(p-r-1))*lowPower μ f r t):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have H:=mul_le_mul' (hTail t ht) (le_refl (ENNReal.ofReal (p*t^(p-1))))
    rw[add_mul,hm t ht q A _,hm t ht r B _] at H
    exact H
  apply (lintegral_mono_ae hAux).trans_eq
  have h1:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-q-1))*highPower μ f q t):=
    (measurable_id.pow_const _).ennreal_ofReal.mul (highPower_measurable μ hf q)
  have h2:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-r-1))*lowPower μ f r t):=
    (measurable_id.pow_const _).ennreal_ofReal.mul (lowPower_measurable μ hf r)
  calc
    _ = (∫⁻t in Ioi (0:ℝ),(ENNReal.ofReal p*A)*(ENNReal.ofReal (t^(p-q-1))*highPower μ f q t))+
        (∫⁻t in Ioi (0:ℝ),(ENNReal.ofReal p*B)*(ENNReal.ofReal (t^(p-r-1))*lowPower μ f r t)) :=
      lintegral_add_left (measurable_const.mul h1) _
    _ = _ :=by
      rw[lintegral_const_mul _ h1,lintegral_const_mul _ h2,
        highPower_layer μ hf hq hqp,lowPower_layer μ hf hp hpr,add_mul]
      simp only [mul_assoc]

end
end R532.CFJLZSelection
