module
public import R532.ActualAnnularBroadScales

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped BigOperators NNReal Topology
noncomputable section

/-- This is the quantitative scalar conversion used on the high-value
set. The final large-K requirements are independent of the multiplier. -/
theorem annular_sharp_to_smooth_high
    (m F:ℝ→ℂ)(hF:Integrable F)(hMF:Integrable (fun x=>m x*F x))
    (hm:ContDiff ℝ 1 m)(hmInt:Integrable (deriv m))
    (L:ℝ≥0)(hmLip:LipschitzWith L m)
    (K a r C V ζ γ b:ℝ)(hK:2≤K)(hb:0<b)(hb1:b<1)
    (hC:0≤C)(hV:0≤V)(hζ:0<ζ)(hγ:0<γ)(hγζ:γ<ζ)(hγ1:γ≤1)
    (hr:K⁻¹≤r)(hr':r≤K^(-b))(hs:Function.support m⊆Icc a (a+r))
    (hM:∀x,‖m x‖≤C)(hTV:∫x,‖deriv m x‖≤C)
    (hLip:(L:ℝ)≤C*K)(hNorm:∫x,‖F x‖≤K^5*V)
    (hKlarge:2*K^(-b)≤K^(-b/2))
    (hK1:(2*C+C/(1-(2:ℝ)^(-ζ)))*(2:ℝ)^ζ*K^(-b*(ζ-γ))≤1/2)
    (hK2:2*C*K^(-93:ℝ)≤1/2)
    (hProj:∀j k,k<2^j→K^(-100:ℝ)≤annularFreqWidth j→annularFreqWidth j≤K^(-b/2)→
      ‖annularFreqIntegral F j k‖≤(annularFreqWidth j)^ζ*V):
    ‖∫x in Ico (-2:ℝ) 2,m x*F x‖≤r^γ*V:=by
  have hK0:0<K:=by linarith
  have hKone:1≤K:=by linarith
  have hr0:0<r:=(inv_pos.mpr hK0).trans_le hr
  have hq:(2:ℝ)^(-ζ)<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let A:ℝ:=2*C+C/(1-(2:ℝ)^(-ζ))
  have hA:0≤A:=add_nonneg (mul_nonneg (by norm_num) hC) (div_nonneg hC (by linarith))
  obtain ⟨j,n,hj,hj',hn,hJn⟩:=annular_widths_for_test K r b hK hb hb1 hr hr' hKlarge
  have H:=annular_smooth_from_dyadic m F hF hMF hm hmInt L hmLip j n a r C V ζ
    hC hV hζ hj hs hM hTV (fun l hl k hk=>hProj _ _ hk (hJn l hl).1 (hJn l hl).2)
  have hwidth:(annularFreqWidth j)^ζ≤(2:ℝ)^ζ*r^ζ:=by
    rw[←Real.mul_rpow (by norm_num :0≤(2:ℝ)) hr0.le]
    exact Real.rpow_le_rpow (annularFreqWidth_pos _).le hj'.le hζ.le
  have hpower:r^ζ≤r^γ*K^(-b*(ζ-γ)):=by
    calc
      _=r^γ*r^(ζ-γ):=by rw[←Real.rpow_add hr0];congr 1;ring
      _≤r^γ*K^(-b*(ζ-γ)):=by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr0.le _)
        rw[Real.rpow_mul hK0.le]
        exact Real.rpow_le_rpow hr0.le hr' (by linarith)
  have hMain:(A*(annularFreqWidth j)^ζ)*V≤(r^γ*V)/2:=by
    calc
      _≤A*((2:ℝ)^ζ*r^ζ)*V:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth hA) hV
      _≤A*((2:ℝ)^ζ*(r^γ*K^(-b*(ζ-γ))))*V:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpower (Real.rpow_nonneg (by norm_num) _)) hA) hV
      _=(A*(2:ℝ)^ζ*K^(-b*(ζ-γ)))*(r^γ*V):=by ring
      _≤(1/2)*(r^γ*V):=mul_le_mul_of_nonneg_right hK1 (mul_nonneg (Real.rpow_nonneg hr0.le _) hV)
      _=_:=by ring
  have hrLower:K⁻¹≤r^γ:=by
    have H:(K⁻¹)^γ≤r^γ:=Real.rpow_le_rpow (inv_nonneg.mpr hK0.le) hr hγ.le
    have he:(K⁻¹)^γ=K^(-γ):=by rw[Real.inv_rpow hK0.le,Real.rpow_neg hK0.le]
    rw[he] at H
    have hE:K⁻¹≤K^(-γ):=by
      rw[←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hKone (by linarith)
    exact hE.trans H
  have hN0:0≤∫x,‖F x‖:=integral_nonneg fun _=>norm_nonneg _
  have hRemainder:(L:ℝ)*annularFreqWidth (j+n)*(∫x,‖F x‖)≤(r^γ*V)/2:=by
    calc
      _≤(C*K)*(2*K^(-100:ℝ))*(K^5*V):=by
        apply mul_le_mul
        · exact mul_le_mul hLip hn.le (annularFreqWidth_pos _).le (mul_nonneg hC hK0.le)
        · exact hNorm
        · exact hN0
        · positivity
      _= (2*C*K^(-93:ℝ))*(K⁻¹*V):=by
        have he:K*K^(-100:ℝ)*K^5=K^(-93:ℝ)*K⁻¹:=by
          calc
            _=K^(1:ℝ)*K^(-100:ℝ)*K^(5:ℝ):=by norm_num [Real.rpow_ofNat]
            _=K^(-93:ℝ)*K^(-1:ℝ):=by rw[←Real.rpow_add hK0,←Real.rpow_add hK0,←Real.rpow_add hK0];norm_num
            _=_:=by rw[Real.rpow_neg_one]
        calc
          _=2*C*(K*K^(-100:ℝ)*K^5)*V:=by ring
          _=_:=by rw[he];ring
      _≤(1/2)*(K⁻¹*V):=mul_le_mul_of_nonneg_right hK2 (mul_nonneg (inv_nonneg.mpr hK0.le) hV)
      _≤(r^γ*V)/2:=by
        have H2:=mul_le_mul_of_nonneg_right hrLower hV
        linarith
  exact H.trans ((add_le_add hMain hRemainder).trans_eq (by ring))

end
end R532
