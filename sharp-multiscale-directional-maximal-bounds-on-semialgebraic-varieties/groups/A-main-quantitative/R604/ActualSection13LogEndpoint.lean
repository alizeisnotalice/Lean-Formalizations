module
public import R604.PublicPaperVocabulary
public import R604.ActualMainTheorem11
@[expose] public section
namespace R604
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualLogInterpolationRate

theorem actual_interp_log_factor {N:ℕ}(hN:1≤N){p A B:ℝ}
    (hp:1<p)(hp2:p<2)(hA:0<A)(hB:0<B):
    ENNReal.ofReal ((actualInterpPowerConstant p)^(1/p:ℝ))*
      (ENNReal.ofReal (A*(N:ℝ)))^(2/p-1:ℝ)*
      (ENNReal.ofReal (B*directionalPhi 1 N))^(2-2/p:ℝ)=
      ENNReal.ofReal (actualInterpolationRateConstant p A B)*ENNReal.ofReal (actualLogInterpolationRate p N):=by
  have hp0:0<p:=by linarith
  have hX:0≤2/p-1:=sub_nonneg.mpr ((le_div_iff₀ hp0).mpr (by linarith))
  have hY:0≤2-2/p:=sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hN':0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hLog:0≤Real.log (2+(N:ℝ)):=Real.log_nonneg (by linarith)
  have hPhi:directionalPhi 1 N=Real.log (2+(N:ℝ)):=by simp [directionalPhi]
  rw [hPhi,ENNReal.ofReal_rpow_of_nonneg (by positivity) hX,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hY,
    Real.mul_rpow hA.le hN'.le,Real.mul_rpow hB.le hLog]
  unfold actualInterpolationRateConstant actualLogInterpolationRate
  have hC:0≤actualInterpPowerConstant p:=by unfold actualInterpPowerConstant;positivity
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _),
    ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _),
    ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hA.le _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hC _),ENNReal.ofReal_mul (Real.rpow_nonneg hN'.le _)]
  ac_rfl

theorem actual_line_hilbert_log_interpolation (n:ℕ){p:ℝ}(hp:1<p)(hp2:p<2):
    ∃M:ℕ,1≤M∧∀D N:ℕ,2≤D→1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D 1 Z→
      worstSubsetNorm Z N lineMaximal (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p 3 ((M:ℝ)*(D:ℝ)^M))*ENNReal.ofReal (actualLogInterpolationRate p N)∧
      worstSubsetNorm Z N lineHilbertMaximal (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p 400000 ((M:ℝ)*(D:ℝ)^M))*ENNReal.ofReal (actualLogInterpolationRate p N):=by
  obtain ⟨M,hM,hUpper⟩:=actual_main_upper_uniform n (actual_hilbert_projective_l2_upper n)
  refine ⟨M,hM,?_⟩
  intro D N hD hN Z hZ
  let B:ℝ:=(M:ℝ)*(D:ℝ)^M
  have hB:0<B:=by dsimp[B];positivity
  have hPhi:0<directionalPhi 1 N:=by simp [directionalPhi];apply Real.log_pos;norm_num;linarith [show (0:ℝ)≤N by positivity]
  have hEq: (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi 1 N)=ENNReal.ofReal (B*directionalPhi 1 N):=by
    dsimp[B]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  have H:=hUpper D 1 N hD hN Z hZ
  rw [hEq] at H
  constructor
  · unfold worstSubsetNorm
    refine iSup_le fun V=>iSup_le fun hV=>iSup_le fun hCard=>?_
    have hL2:strongOperatorNorm 2 (lineMaximal V)≤ENNReal.ofReal (B*directionalPhi 1 N):=
      by
      have h:strongOperatorNorm 2 (lineMaximal V)≤worstSubsetNorm Z N lineMaximal 2:=by
        unfold worstSubsetNorm;exact le_iSup_of_le V (le_iSup_of_le hV (le_iSup_of_le hCard le_rfl))
      exact h.trans H.1
    exact (actual_line_strong_interpolation n V N hN hCard (mul_pos hB hPhi) hp hp2 hL2).trans_eq
      (actual_interp_log_factor hN hp hp2 (by norm_num) hB)
  · unfold worstSubsetNorm
    refine iSup_le fun V=>iSup_le fun hV=>iSup_le fun hCard=>?_
    have hL2:strongOperatorNorm 2 (lineHilbertMaximal V)≤ENNReal.ofReal (B*directionalPhi 1 N):=
      by
      have h:strongOperatorNorm 2 (lineHilbertMaximal V)≤worstSubsetNorm Z N lineHilbertMaximal 2:=by
        unfold worstSubsetNorm;exact le_iSup_of_le V (le_iSup_of_le hV (le_iSup_of_le hCard le_rfl))
      exact h.trans H.2
    have hV0:∀v∈V,v≠0:=fun v hv=>projectiveRep_ne_zero (hZ.2.1 v (hV hv))
    exact (actual_hilbert_strong_interpolation n V hV0 N hN hCard (mul_pos hB hPhi) hp hp2 hL2).trans_eq
      (actual_interp_log_factor hN hp hp2 (by norm_num) hB)

theorem actual_plane_log_interpolation (n:ℕ){p:ℝ}(hp:1<p)(hp2:p<2):
    ∃M:ℕ,1≤M∧∀d k D N:ℕ,0<d→d<n→2≤D→1≤N→min k (n-d)=1→∀Z:Set (PlaneMatrix n),PlaneCarrier d k D Z→
      worstSubsetNorm Z N (planeMaximal d) (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p (actualPlaneWeakConstant d) ((M:ℝ)*(D:ℝ)^M))*
          ENNReal.ofReal (actualLogInterpolationRate p N):=by
  obtain ⟨M,hM,hUpper⟩:=actual_plane_theorem_upper n
  refine ⟨M,hM,?_⟩
  intro d k D N hd hdn hD hN hk Z hZ
  let B:ℝ:=(M:ℝ)*(D:ℝ)^M
  have hB:0<B:=by dsimp[B];positivity
  have hA:0<actualPlaneWeakConstant d:=by
    unfold actualPlaneWeakConstant;exact mul_pos (ENNReal.toReal_pos (HL.unitVolume_pos d).ne' (HL.unitVolume_ne_top d)) (by positivity)
  have hPhi:0<directionalPhi 1 N:=by simp [directionalPhi];apply Real.log_pos;norm_num;linarith [show (0:ℝ)≤N by positivity]
  have H:=hUpper d k D N hd hdn hD hN Z hZ
  rw [hk] at H
  unfold worstSubsetNorm
  refine iSup_le fun V=>iSup_le fun hV=>iSup_le fun hCard=>?_
  have hL2:strongOperatorNorm 2 (planeMaximal d V)≤ENNReal.ofReal (B*directionalPhi 1 N):=by
    have hL:strongOperatorNorm 2 (planeMaximal d V)≤worstSubsetNorm Z N (planeMaximal d) 2:=
      le_iSup_of_le V (le_iSup_of_le hV (le_iSup_of_le hCard le_rfl))
    apply (hL.trans H).trans_eq
    dsimp[B]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  exact (actual_plane_strong_interpolation hd V (fun P hP=>hZ.1 P (hV hP)) N hN hCard (mul_pos hB hPhi) hp hp2 hL2).trans_eq
    (actual_interp_log_factor hN hp hp2 hA hB)
end
end R604
