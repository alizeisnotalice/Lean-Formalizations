module
public import R532.ActualWWGlobalCDepth

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

/-- The B/C frame denominator is bounded by a single exact power
of the bookkeeping constant. No log or fixed-factor absorption
is assumed. -/
theorem wwGlobal_normalized_denominator {J K α h Jmass Gplus:ℝ}
    (hJ:1440 ≤ J)(hK:0<K)(hα:0<α)(hh:0 ≤ h)
    (hm:0<Jmass)(hG:0<Gplus)(hM:Jmass ≤ J^(12:ℝ))(hF:Gplus ≤ J^(8:ℝ)*α^(-h)):
    0<1440*K*(2*Jmass)^2*Gplus*(2*Jmass) ∧
    1440*K*(2*Jmass)^2*Gplus*(2*Jmass) ≤ K*J^(58:ℝ)*α^(-h):=by
  have hJ0:0<J:=by linarith
  have hJ1:1 ≤ J:=by linarith
  have hL:2*Jmass ≤ J^(13:ℝ):=by
    have H:=mul_le_mul (show (2:ℝ) ≤ J by linarith) hM hm.le hJ0.le
    rw [show J*J^(12:ℝ)=J^(13:ℝ) by norm_num [Real.rpow_natCast,pow_succ,mul_comm]] at H
    exact H
  have hL3:(2*Jmass)^3 ≤ J^(39:ℝ):=by
    have H:=pow_le_pow_left₀ (by positivity:0 ≤ 2*Jmass) hL 3
    rw [←Real.rpow_mul_natCast hJ0.le] at H
    norm_num at H ⊢
    exact H
  refine ⟨by positivity,?_⟩
  calc
    _ = 1440*K*(2*Jmass)^3*Gplus:=by ring
    _ ≤ J*K*J^(39:ℝ)*(J^(8:ℝ)*α^(-h)):=mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right hJ hK.le) hL3 (by positivity) (by positivity)) hF hG.le (by positivity)
    _ = K*J^(48:ℝ)*α^(-h):=by
      rw [show J^(48:ℝ)=J^1*J^(39:ℝ)*J^(8:ℝ) by rw [←Real.rpow_natCast,←Real.rpow_add hJ0,←Real.rpow_add hJ0];norm_num]
      ring
    _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hJ1 (show (48:ℝ)≤58 by norm_num)) hK.le) (by positivity)

/-- A common exact receiver for both B and C. Here r is the actual
reserved suffix gain: e/2 for B, sqrt(η)e/4 for C. -/
theorem wwGlobal_normalized_frame_scalar {J K α h r q cbase d e g den Q U:ℝ}
    (hJ:1≤J)(hK:0<K)(hα:0<α)(hd:0<d)(hc:0 ≤ cbase)(hden:0<den)(hQ:0 ≤ Q)
    (hg:1/J ≤ g)(hD:den ≤ K*J^(58:ℝ)*α^(-h))
    (hAbs:J^(q+60)*α^(r-h) ≤ 1)
    (hOut:(cbase*K*J^(-q)*d^(e/2)*α^(-r))*(g/den)*d^(e/2)*Q ≤ U):
    J*cbase*d^e*Q ≤ U:=by
  have hJ0:0<J:=by linarith
  have hMain:J*den ≤ K*J^(-q)*α^(-r)*g:=by
    have hRhs:0 ≤ J^(-q-1)*α^(-r):=by positivity
    have hPow:J^(59:ℝ)*α^(-h) ≤ J^(-q-1)*α^(-r):=by
      calc
        _=(J^(q+60)*α^(r-h))*(J^(-q-1)*α^(-r)):=by
          rw [show (J^(q+60)*α^(r-h))*(J^(-q-1)*α^(-r))=(J^(q+60)*J^(-q-1))*(α^(r-h)*α^(-r)) by ring,
            ←Real.rpow_add hJ0,←Real.rpow_add hα]
          congr 2 <;> ring
        _ ≤ _:=mul_le_of_le_one_left hRhs hAbs
    calc
      _ ≤ J*(K*J^(58:ℝ)*α^(-h)):=mul_le_mul_of_nonneg_left hD hJ0.le
      _ = K*(J^(59:ℝ)*α^(-h)):=by
        rw [show J^(59:ℝ)=J^1*J^(58:ℝ) by rw [←Real.rpow_natCast,←Real.rpow_add hJ0];norm_num]
        ring
      _ ≤ K*(J^(-q-1)*α^(-r)):=mul_le_mul_of_nonneg_left hPow hK.le
      _ = K*J^(-q)*α^(-r)*(1/J):=by
        rw [show -q-1= -q+(-1) by ring,Real.rpow_add hJ0,Real.rpow_neg hJ0.le,show J^(-1:ℝ)=1/J by rw [Real.rpow_neg hJ0.le,Real.rpow_one,one_div]]
        ring
      _ ≤ _:=mul_le_mul_of_nonneg_left hg (by positivity)
  have hCoeff:J ≤ (K*J^(-q)*α^(-r)*g)/den:=(le_div_iff₀ hden).mpr hMain
  apply hOut.trans'
  calc
    _ ≤ ((K*J^(-q)*α^(-r)*g)/den)*(cbase*d^e*Q):=by convert mul_le_mul_of_nonneg_right hCoeff (show 0 ≤ cbase*d^e*Q by positivity) using 1 <;> ring
    _=_:=by rw [show e=e/2+e/2 by ring,Real.rpow_add hd];ring

theorem wwGlobal_normalized_B_scalar {J K α R d q e cbase g Jmass Gplus Q U:ℝ}
    (hJ:1440 ≤ J)(hK:1 ≤ K)(hα:0<α)(hR:0<R)(hd:d=R*α)
    (hc:0 ≤ cbase)(hQ:0 ≤ Q)(hm:0<Jmass)(hG:0<Gplus)
    (hg:1/J ≤ g)(hM:Jmass ≤ J^(10:ℝ))(hF:Gplus ≤ J)
    (hAbs:J^(q+60)*α^(e/2) ≤ 1)
    (hOut:(cbase*K*J^(-q)*R^(e/2))*(g/(1440*K*(2*Jmass)^2*Gplus*(2*Jmass)))*d^(e/2)*Q ≤ U):
    J*cbase*d^e*Q ≤ U:=by
  have hJ1:1 ≤ J:=by linarith
  have hK0:0<K:=by linarith
  have hd0:0<d:=hd.symm ▸ mul_pos hR hα
  obtain ⟨hdp,hD⟩:=wwGlobal_normalized_denominator (h:=0) hJ hK0 hα le_rfl hm hG
    (hM.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)))
    (by rw [neg_zero,Real.rpow_zero,mul_one];exact hF.trans ((Real.rpow_one J).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hJ1 (show (1:ℝ)≤8 by norm_num))))
  have hRpow:R^(e/2)=d^(e/2)*α^(-e/2):=by
    rw [hd,Real.mul_rpow hR.le hα.le,show -e/2=-(e/2) by ring,mul_assoc,←Real.rpow_add hα]
    simp
  rw [hRpow,←mul_assoc] at hOut
  exact wwGlobal_normalized_frame_scalar hJ1 hK0 hα hd0 hc hdp hQ hg hD (by simpa using hAbs) (by simpa only [show -(e/2)= -e/2 by ring] using hOut)

theorem wwGlobal_normalized_C_scalar {J K α d η q e cbase g Jmass Gplus Q U:ℝ}
    (hJ:1440 ≤ J)(hK:1 ≤ K)(hα:0<α)(hd:0<d)(hη:0 ≤ η)
    (hc:0 ≤ cbase)(hQ:0 ≤ Q)(hm:0<Jmass)(hG:0<Gplus)
    (hg:1/J ≤ g)(hM:Jmass ≤ J^(12:ℝ))(hF:Gplus ≤ J^(8:ℝ)*α^(-η))
    (hAbs:J^(q+60)*α^(Real.sqrt η*e/4-η) ≤ 1)
    (hOut:(cbase*K*J^(-q)*d^(e/2)*α^(-Real.sqrt η*e/4))*(g/(1440*K*(2*Jmass)^2*Gplus*(2*Jmass)))*d^(e/2)*Q ≤ U):
    J*cbase*d^e*Q ≤ U:=by
  have hJ1:1≤J:=by linarith
  have hK0:0<K:=by linarith
  obtain ⟨hdp,hD⟩:=wwGlobal_normalized_denominator hJ hK0 hα hη hm hG hM hF
  exact wwGlobal_normalized_frame_scalar (r:=Real.sqrt η*e/4) hJ1 hK0 hα hd hc hdp hQ hg hD hAbs
    (by simpa only [show -(Real.sqrt η*e/4)= -Real.sqrt η*e/4 by ring] using hOut)

end
end R532.OS29
