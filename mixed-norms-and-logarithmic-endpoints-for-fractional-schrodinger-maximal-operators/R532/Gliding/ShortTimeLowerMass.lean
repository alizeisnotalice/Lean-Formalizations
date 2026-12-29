module
public import R532.Gliding.ShortTimeStationaryLower

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortNear_model_power {α s γ b A r:ℝ}(hA:0<A)(hr:0<r)(hb:0<b)(hκ:actualKernelKappa α s=1/b):
    (A^(-α*shortTimeTheta α s)*r^(-actualKernelKappa α s)/(actualLogLevel 1 (1/r))^γ)^b=
      A^(-α*shortTimeTheta α s*b)*shortSmallLogDensity (b*γ) r:=by
  unfold shortSmallLogDensity
  rw [Real.div_rpow (by positivity) (Real.rpow_nonneg (actualLogLevel_pos 1 _).le _),
    Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hA.le,←Real.rpow_mul hr.le,
    ←Real.rpow_mul (actualLogLevel_pos 1 _).le,hκ,show -(1/b)*b= -1 by field_simp,Real.rpow_neg_one,
    div_eq_mul_inv,←Real.rpow_neg (actualLogLevel_pos 1 _).le,show -(γ*b)=-(b*γ) by ring]
  ring

theorem shortNear_lower_mass {α s γ b:ℝ}(hb:0<b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(c:ℝ)(hc:0<c):
    ∃d>0,∀ᶠ A:ℝ in atTop,∀K:ℝ→ℂ,
      (∀r:ℝ,0<r → r≤A^(-(2:ℝ)) →
        c*A^(-α*shortTimeTheta α s)*r^(-actualKernelKappa α s)/(actualLogLevel 1 (1/r))^γ≤‖K r‖)→
      ENNReal.ofReal (d*shortFiniteRate α s γ b A)≤
        (∫⁻ r in Ioc (0:ℝ) (A^(-(2:ℝ))),‖K r‖ₑ^b)^(1/b):=by
  obtain ⟨B,hB,C,hC,hLog⟩:=shortSmallLogDensity_rate (β:=b*γ) (k:=2) hγ (by norm_num)
  obtain ⟨_,_,hInt⟩:=shortSmallLogDensity_mass hγ
  let d:=c*B^(1/b)
  have hd:0<d:=by unfold d;positivity
  refine ⟨d,hd,?_⟩
  filter_upwards [hLog,eventually_ge_atTop (Real.exp 1)] with A hLog hA
  intro K hK
  have hA0:0<A:=(Real.exp_pos 1).trans_le hA
  have hA1:1≤A:=(Real.one_le_exp (by norm_num)).trans hA
  let R:=A^(-(2:ℝ))
  have hR:0<R:=Real.rpow_pos_of_pos hA0 _
  have hRInv:Real.exp 1≤1/R:=by
    unfold R
    rw [Real.rpow_neg hA0.le,one_div,inv_inv]
    exact hA.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA1 (show (1:ℝ)≤2 by norm_num))
  let Q:=fun r:ℝ=>c^b*A^(-α*shortTimeTheta α s*b)*shortSmallLogDensity (b*γ) r
  have hQ:IntegrableOn Q (Ioc 0 R):=by
    exact ((hInt R hR hRInv).1.const_mul (c^b*A^(-α*shortTimeTheta α s*b)))
  have hQpos:∀r∈Ioc (0:ℝ) R,0≤Q r:=by
    intro r hr;have hr0:0<r:=hr.1
    unfold Q shortSmallLogDensity
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hA0.le _))
      (mul_nonneg (inv_nonneg.mpr hr0.le) (Real.rpow_nonneg (actualLogLevel_pos 1 _).le _))
  have H:(∫⁻ r in Ioc (0:ℝ) R,ENNReal.ofReal (Q r))≤∫⁻ r in Ioc (0:ℝ) R,‖K r‖ₑ^b:=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr
    have hp:0≤A^(-α*shortTimeTheta α s)*r^(-actualKernelKappa α s)/(actualLogLevel 1 (1/r))^γ:=div_nonneg (mul_nonneg (Real.rpow_nonneg hA0.le _) (Real.rpow_nonneg hr.1.le _)) (Real.rpow_nonneg (actualLogLevel_pos 1 _).le _)
    have H':=(Real.rpow_le_rpow (by rw [mul_assoc,mul_div_assoc];exact mul_nonneg hc.le hp : 0≤c*A^(-α*shortTimeTheta α s)*r^(-actualKernelKappa α s)/(actualLogLevel 1 (1/r))^γ)
      (hK r hr.1 hr.2) hb.le)
    have hEq:Q r=(c*(A^(-α*shortTimeTheta α s)*r^(-actualKernelKappa α s)/(actualLogLevel 1 (1/r))^γ))^b:=by
      rw [Real.mul_rpow hc.le hp,shortNear_model_power hA0 hr.1 hb hκ]
      unfold Q;ring
    rw [hEq,←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hb.le]
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_assoc,mul_div_assoc] using H'
  rw [←ofReal_integral_eq_lintegral_ofReal hQ (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr;exact hQpos r hr)] at H
  have hPow: (d*shortFiniteRate α s γ b A)^b≤ ∫r in Ioc (0:ℝ) R,Q r:=by
    unfold Q
    rw [integral_const_mul,Real.mul_rpow hd.le (shortFiniteRate_pos hA0).le,shortFiniteRate_power hA0 hb]
    unfold d
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hB.le _),←Real.rpow_mul hB.le,one_div_mul_cancel hb.ne',Real.rpow_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hLog.1 (by positivity : 0≤c^b*A^(-α*shortTimeTheta α s*b)))
    exact le_of_eq (by ring)
  have HH:=ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal hPow).trans H) (by positivity:0≤1/b)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (mul_nonneg hd.le (shortFiniteRate_pos hA0).le) _) (by positivity),
    ←Real.rpow_mul (mul_nonneg hd.le (shortFiniteRate_pos hA0).le),show b*(1/b)=1 by field_simp,Real.rpow_one] at HH
  exact HH

theorem shortStationary_finite_lower_mass {α s γ b:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1/2)
    (hb:0<b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b):
    ∃d>0,∀ᶠ A:ℝ in atTop,
      ENNReal.ofReal (d*shortFiniteRate α s γ b A)≤
        (∫⁻ r in Ioc (0:ℝ) (A^(-(2:ℝ))),‖actualFractionalKernel α s γ 0 0 (A^(-α)) r-
          actualFractionalKernel α s γ 0 0 0 r‖ₑ^b)^(1/b):=by
  have hγ0:0≤γ:=by by_contra h;have H:=mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_lt (lt_of_not_ge h));linarith
  obtain ⟨c,hc,hL⟩:=shortStationary_diff_lower hα hα1 hs hs1 hγ0
  obtain ⟨d,hd,hD⟩:=shortNear_lower_mass (α:=α) (s:=s) hb hγ hκ c hc
  refine ⟨d,hd,?_⟩
  filter_upwards [hL,hD] with A hL hD
  exact hD _ hL

end
end R532
