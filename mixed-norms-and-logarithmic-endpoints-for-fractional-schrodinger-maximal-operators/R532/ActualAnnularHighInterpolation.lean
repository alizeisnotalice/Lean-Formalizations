module
public import R532.ActualAnnularSmoothEndpoints

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section

theorem high_only_interpolation {β:Type*}[MeasurableSpace β](ν:Measure β)
    (T:LineL2→β→ℂ)(hMeas:∀f,Measurable (T f))(hAdd:∀f g x,T (f+g) x=T f x+T g x)
    {p q:ℝ}(hq:0<q)(hqp:q<p)(A:ℝ≥0∞)
    (hQ:∀f,(∫⁻x,‖T f x‖ₑ^q∂ν)≤A*(∫⁻x,‖f x‖ₑ^q))
    (hLow:∀f:LineL2,∀t>0,∀x,‖T (amplitudeLow f t) x‖≤t/2)
    (f:LineL2):
    (∫⁻x,‖T f x‖ₑ^p∂ν)≤
      (ENNReal.ofReal p*(ENNReal.ofReal (2^q)*A)*ENNReal.ofReal (1/(p-q)))*(∫⁻x,‖f x‖ₑ^p):=by
  have H:=distribution_interpolation volume ν (Lp.stronglyMeasurable f).measurable (hMeas f)
    hq hqp (show p<p+1 by linarith) (ENNReal.ofReal (2^q)*A) 0
      (fun t ht=>by
        simp only [zero_mul,add_zero]
        have hSet:{x|t<‖T f x‖}⊆{x|t/2<‖T (amplitudeHigh f t) x‖}:=by
          intro x hx
          change t<‖T f x‖ at hx
          change t/2<‖T (amplitudeHigh f t) x‖
          have hn:=norm_add_le (T (amplitudeHigh f t) x) (T (amplitudeLow f t) x)
          have he:T f x=T (amplitudeHigh f t) x+T (amplitudeLow f t) x:=by rw[←hAdd,amplitudeSplit_add]
          rw[he] at hx
          linarith[hLow f t ht x]
        apply (measure_mono hSet).trans ((power_chebyshev ν (hMeas _) ht hq).trans ?_)
        have hH:=hQ (amplitudeHigh f t)
        rw[amplitudeHigh_power f t q hq] at hH
        calc
          _ ≤ ENNReal.ofReal (2^q)*ENNReal.ofReal (t^(-q))*(A*highPower volume f q t):=mul_le_mul' le_rfl hH
          _ = _:=by simp only [mul_assoc,mul_left_comm,mul_comm])
  simpa using H

end
end R532.CFJLZSelection
