module
public import R532.ActualAnnularAmplitudeSplit

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section

theorem power_chebyshev {α:Type*}[MeasurableSpace α](μ:Measure α)
    {g:α→ℂ}(hg:Measurable g){t p:ℝ}(ht:0<t)(hp:0<p):
    μ {x|t/2<‖g x‖}≤
      ENNReal.ofReal (2^p)*ENNReal.ofReal (t^(-p))*(∫⁻x,‖g x‖ₑ^p∂μ):=by
  let ε:=ENNReal.ofReal ((t/2)^p)
  have he:0<(t/2)^p:=Real.rpow_pos_of_pos (by positivity) _
  have hε:ε≠0:=by exact ne_of_gt (ENNReal.ofReal_pos.mpr he)
  have hε':ε≠⊤:=ENNReal.ofReal_ne_top
  have hM:=meas_ge_le_lintegral_div (μ:=μ) (hg.eNorm.pow_const p).aemeasurable hε hε'
  have hs:{x|t/2<‖g x‖}⊆{x|ε≤‖g x‖ₑ^p}:=by
    intro x hx
    change t/2<‖g x‖ at hx
    change ENNReal.ofReal ((t/2)^p)≤_
    rw[←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le] 
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hx.le hp.le)
  apply (measure_mono hs).trans (hM.trans_eq ?_)
  have hInv:ε⁻¹=ENNReal.ofReal (2^p)*ENNReal.ofReal (t^(-p)):=by
    unfold ε
    rw[←ENNReal.ofReal_inv_of_pos he,←ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    congr 1
    rw[Real.div_rpow ht.le (by norm_num),inv_div,Real.rpow_neg ht.le,div_eq_mul_inv]
  rw[div_eq_mul_inv,hInv]
  ac_rfl

theorem linear_distribution {β:Type*}[MeasurableSpace β](ν:Measure β)
    (T:LineL2→β→ℂ)(hMeas:∀f,Measurable (T f))(hAdd:∀f g x,T (f+g) x=T f x+T g x)
    {q r:ℝ}(hq:0<q)(hr:0<r)(A B:ℝ≥0∞)
    (hQ:∀f,(∫⁻x,‖T f x‖ₑ^q∂ν)≤A*(∫⁻x,‖f x‖ₑ^q))
    (hR:∀f,(∫⁻x,‖T f x‖ₑ^r∂ν)≤B*(∫⁻x,‖f x‖ₑ^r))
    (f:LineL2){t:ℝ}(ht:0<t):
    ν {x|t<‖T f x‖}≤
      (ENNReal.ofReal (2^q)*A)*ENNReal.ofReal (t^(-q))*highPower volume f q t+
      (ENNReal.ofReal (2^r)*B)*ENNReal.ofReal (t^(-r))*lowPower volume f r t:=by
  let H:=amplitudeHigh f t
  let L:=amplitudeLow f t
  have hSet:{x|t<‖T f x‖}⊆{x|t/2<‖T H x‖}∪{x|t/2<‖T L x‖}:=by
    intro x hx
    by_contra h
    change t<‖T f x‖ at hx
    simp only [Set.mem_union,Set.mem_setOf_eq,not_or] at h
    have hn:=norm_add_le (T H x) (T L x)
    have he:T f x=T H x+T L x:=by rw[←hAdd,amplitudeSplit_add]
    rw[he] at hx
    have h1:‖T H x‖≤t/2:=le_of_not_gt h.1
    have h2:‖T L x‖≤t/2:=le_of_not_gt h.2
    linarith
  apply (measure_mono hSet).trans (measure_union_le _ _)
    |>.trans ?_
  have hH:ν {x|t/2<‖T H x‖}≤ENNReal.ofReal (2^q)*ENNReal.ofReal (t^(-q))*(A*highPower volume f q t):=by
    apply (power_chebyshev ν (hMeas H) ht hq).trans
    gcongr
    simpa [H,amplitudeHigh_power f t q hq] using hQ H
  have hL:ν {x|t/2<‖T L x‖}≤ENNReal.ofReal (2^r)*ENNReal.ofReal (t^(-r))*(B*lowPower volume f r t):=by
    apply (power_chebyshev ν (hMeas L) ht hr).trans
    gcongr
    simpa [L,amplitudeLow_power f t r hr] using hR L
  convert add_le_add hH hL using 1 <;> simp only [mul_comm,mul_assoc,mul_left_comm]

theorem linear_interpolation {β:Type*}[MeasurableSpace β](ν:Measure β)
    (T:LineL2→β→ℂ)(hMeas:∀f,Measurable (T f))(hAdd:∀f g x,T (f+g) x=T f x+T g x)
    {p q r:ℝ}(hq:0<q)(hqp:q<p)(hpr:p<r)(A B:ℝ≥0∞)
    (hQ:∀f,(∫⁻x,‖T f x‖ₑ^q∂ν)≤A*(∫⁻x,‖f x‖ₑ^q))
    (hR:∀f,(∫⁻x,‖T f x‖ₑ^r∂ν)≤B*(∫⁻x,‖f x‖ₑ^r))
    (f:LineL2):
    (∫⁻x,‖T f x‖ₑ^p∂ν)≤
      (ENNReal.ofReal p*(ENNReal.ofReal (2^q)*A)*ENNReal.ofReal (1/(p-q))+
       ENNReal.ofReal p*(ENNReal.ofReal (2^r)*B)*ENNReal.ofReal (1/(r-p)))*(∫⁻x,‖f x‖ₑ^p):=
   distribution_interpolation volume ν (Lp.stronglyMeasurable f).measurable (hMeas f) hq hqp hpr _ _
      (fun t ht=>linear_distribution ν T hMeas hAdd hq (by linarith) A B hQ hR f ht)

end
end R532.CFJLZSelection
