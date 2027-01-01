module
public import R604.ActualInterpolationRates
public import R604.ActualPlaneTheorem12
public import R604.ActualPlaneNorm
public import R604.ActualGroupNorm
@[expose] public section
namespace R604
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem actual_plane_strong_p_upper (n:ℕ){p:ℝ}(hp:1<p)(hp2:p<2):
    ∃M:ℕ,1≤M∧∀d k D N:ℕ,0<d→d<n→2≤D→1≤N→2≤min k (n-d)→∀Z:Set (PlaneMatrix n),PlaneCarrier d k D Z→
      worstSubsetNorm Z N (planeMaximal d) (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p (actualPlaneWeakConstant d) ((M:ℝ)*(D:ℝ)^M))*
          ENNReal.ofReal ((N:ℝ)^((((↑(min k (n-d):ℕ):ℝ)+1)/p-1)/(↑(min k (n-d):ℕ):ℝ))):=by
  obtain ⟨M,hM,hUpper⟩:=actual_plane_theorem_upper n
  refine ⟨M,hM,?_⟩
  intro d k D N hd hdn hD hN hk Z hZ
  let j:=min k (n-d)
  let B:ℝ:=(M:ℝ)*(D:ℝ)^M
  have hB:0<B:=by dsimp[B];positivity
  have hA:0<actualPlaneWeakConstant d:=by
    unfold actualPlaneWeakConstant;exact mul_pos (ENNReal.toReal_pos (HL.unitVolume_pos d).ne' (HL.unitVolume_ne_top d)) (by positivity)
  have hPhi:0<directionalPhi j N:=by
    simp [directionalPhi,show j≠0 by omega,show j≠1 by omega];positivity
  unfold worstSubsetNorm
  refine iSup_le fun V=>iSup_le fun hV=>iSup_le fun hCard=>?_
  have hL2:strongOperatorNorm 2 (planeMaximal d V)≤ENNReal.ofReal (B*directionalPhi j N):=by
    have H:strongOperatorNorm 2 (planeMaximal d V)≤worstSubsetNorm Z N (planeMaximal d) 2:=by
      unfold worstSubsetNorm;exact le_iSup_of_le V (le_iSup_of_le hV (le_iSup_of_le hCard le_rfl))
    apply (H.trans (hUpper d k D N hd hdn hD hN Z hZ)).trans_eq
    dsimp [B]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  apply (actual_plane_strong_interpolation hd V (fun P hP=>hZ.1 P (hV hP)) N hN hCard (mul_pos hB hPhi) hp hp2 hL2).trans_eq
  exact actual_interp_rate_factor hk hN hp hp2 hA hB

theorem actual_plane_weak_upper {n d k D N:ℕ}(hd:0<d){Z:Set (PlaneMatrix n)}(hZ:PlaneCarrier d k D Z):
    worstSubsetWeakOne Z N (planeMaximal d)≤(N:ℝ≥0∞)*(HL.unitVolume d*(3:ℝ≥0∞)^d):=by
  unfold worstSubsetWeakOne
  refine iSup_le fun V=>iSup_le fun hV=>iSup_le fun hCard=>?_
  exact (actual_plane_norm_weak_one hd V (fun P hP=>hZ.1 P (hV hP))).trans (mul_le_mul' (by exact_mod_cast hCard) le_rfl)

theorem actual_line_weak_upper (n:ℕ){N:ℕ}{Z:Set (Ambient (n+1))}:
    worstSubsetWeakOne Z N lineMaximal≤(N:ℝ≥0∞)*3:=by
  unfold worstSubsetWeakOne
  exact iSup_le fun V=>iSup_le fun _=>iSup_le fun hCard=>(actual_line_norm_weak_one n V).trans (mul_le_mul' (by exact_mod_cast hCard) le_rfl)

theorem actual_hilbert_weak_upper (n:ℕ){N:ℕ}{Z:Set (Ambient (n+1))}(hZ:∀v∈Z,v≠0):
    worstSubsetWeakOne Z N lineHilbertMaximal≤(N:ℝ≥0∞)*400000:=by
  unfold worstSubsetWeakOne
  exact iSup_le fun V=>iSup_le fun hV=>iSup_le fun hCard=>(actual_hilbert_norm_weak_one n V (fun v hv=>hZ v (hV hv))).trans (mul_le_mul' (by exact_mod_cast hCard) le_rfl)
end
end R604
