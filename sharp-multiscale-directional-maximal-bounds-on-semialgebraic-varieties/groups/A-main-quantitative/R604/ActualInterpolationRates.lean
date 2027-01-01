module
public import R604.PublicPaperVocabulary
public import R604.ActualDirectionalInterpolation
public import R604.ActualLineGroupEquality
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualInterpolationRateConstant

theorem actual_interp_rate_factor {k N:ℕ}(hk:2≤k)(hN:1≤N){p A B:ℝ}
    (hp:1<p)(hp2:p<2)(hA:0<A)(hB:0<B):
    ENNReal.ofReal ((actualInterpPowerConstant p)^(1/p:ℝ))*
      (ENNReal.ofReal (A*(N:ℝ)))^(2/p-1:ℝ)*
      (ENNReal.ofReal (B*directionalPhi k N))^(2-2/p:ℝ)=
      ENNReal.ofReal (actualInterpolationRateConstant p A B)*ENNReal.ofReal ((N:ℝ)^((((k:ℝ)+1)/p-1)/k)):=by
  have hp0:0<p:=by linarith
  have hX:0≤2/p-1:=sub_nonneg.mpr ((le_div_iff₀ hp0).mpr (by linarith))
  have hY:0≤2-2/p:=sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hN':0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hk':0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hPhi:directionalPhi k N=(N:ℝ)^(((k:ℝ)-1)/(2*k):ℝ):=by
    simp [directionalPhi,show k≠0 by omega,show k≠1 by omega]
  rw [hPhi,ENNReal.ofReal_rpow_of_nonneg (by positivity) hX,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hY,
    Real.mul_rpow hA.le hN'.le,Real.mul_rpow hB.le (Real.rpow_nonneg hN'.le _),
    ←Real.rpow_mul hN'.le]
  have hExp:(2/p-1)+(((k:ℝ)-1)/(2*k))*(2-2/p)=(((k:ℝ)+1)/p-1)/k:=by
    field_simp;ring
  unfold actualInterpolationRateConstant
  have hC:0≤actualInterpPowerConstant p:=by unfold actualInterpPowerConstant;positivity
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _),
    ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _),
    ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hA.le _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
  have H:ENNReal.ofReal ((N:ℝ)^(2/p-1:ℝ))*ENNReal.ofReal ((N:ℝ)^((((k:ℝ)-1)/(2*k))*(2-2/p):ℝ))=
      ENNReal.ofReal ((N:ℝ)^((((k:ℝ)+1)/p-1)/k)):=by
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hN'.le _),←Real.rpow_add hN',hExp]
  rw [←H]
  ac_rfl

theorem actual_line_strong_p_upper (n k:ℕ)(hk:2≤k){p:ℝ}(hp:1<p)(hp2:p<2):
    ∃M:ℕ,1≤M∧∀D N:ℕ,2≤D→1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      worstSubsetNorm Z N lineMaximal (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p 3 ((M:ℝ)*(D:ℝ)^M))*
          ENNReal.ofReal ((N:ℝ)^((((k:ℝ)+1)/p-1)/k)):=by
  obtain ⟨M,hM,hUpper⟩:=actual_line_positive_l2_upper n k
  refine ⟨M,hM,?_⟩
  intro D N hD hN Z hZ
  let B:ℝ:=(M:ℝ)*(D:ℝ)^M
  have hB:0<B:=by dsimp [B];positivity
  have hPhi:0<directionalPhi k N:=by
    simp [directionalPhi,show k≠0 by omega,show k≠1 by omega];positivity
  unfold worstSubsetNorm
  refine iSup_le fun V=>iSup_le fun hV=>iSup_le fun hCard=>?_
  have hL2:strongOperatorNorm 2 (lineMaximal V)≤ENNReal.ofReal (B*directionalPhi k N):=by
    have H:strongOperatorNorm 2 (lineMaximal V)≤worstSubsetNorm Z N lineMaximal 2:=by
      unfold worstSubsetNorm;exact le_iSup_of_le V (le_iSup_of_le hV (le_iSup_of_le hCard le_rfl))
    apply (H.trans (hUpper hD hN hZ)).trans_eq
    dsimp [B]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  apply (actual_line_strong_interpolation n V N hN hCard (mul_pos hB hPhi) hp hp2 hL2).trans_eq
  exact actual_interp_rate_factor hk hN hp hp2 (by norm_num) hB

end
end R604
