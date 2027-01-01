module
public import R604.ActualCurveNorm

@[expose] public section
namespace R604
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def curveCriticalConstant (n:ℕ):ℝ:=min (curveLogConstant n/2) (lowerDimensionConstant n 1 2/102)

theorem curveCriticalConstant_pos {n:ℕ} (hn:0<n):0<curveCriticalConstant n:=by
  unfold curveCriticalConstant
  exact lt_min (div_pos (curveLogConstant_pos hn) (by norm_num)) (div_pos (lowerDimensionConstant_pos hn (by norm_num)) (by norm_num))

theorem curve_log_card (N:ℕ) (hN:0<N):
    0<Real.log (2+(N:ℝ)) ∧ Real.log (2+(N:ℝ))≤Real.log (N:ℝ)+2:=by
  have hNR:1≤(N:ℝ):=by exact_mod_cast hN
  have hNR0:0<(N:ℝ):=by linarith
  have H:=Real.log_le_log (by positivity:0<2+(N:ℝ)) (show 2+(N:ℝ)≤3*N by linarith)
  rw [Real.log_mul (by norm_num) hNR0.ne'] at H
  exact ⟨Real.log_pos (by linarith),by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(3:ℝ))]⟩

theorem actual_curve_allN_lower (n N:ℕ) (hN:0<N) (Z:Set (Ambient (n+1)))
    (hRep:∀v∈Z,IsProjectiveRep v) (hDim:hasCoordinateInterior Z 1):
    ENNReal.ofReal (curveCriticalConstant (n+1)*Real.log (2+(N:ℝ)))≤worstSubsetNorm Z N lineMaximal 2 ∧
    ENNReal.ofReal (curveCriticalConstant (n+1)*Real.log (2+(N:ℝ)))≤worstSubsetNorm Z N lineHilbertMaximal 2:=by
  have hNR:1≤(N:ℝ):=by exact_mod_cast hN
  have hLog:=curve_log_card N hN
  have hc:0<curveCriticalConstant (n+1):=curveCriticalConstant_pos (Nat.succ_pos n)
  by_cases hBig:100≤Real.log (N:ℝ)
  · have hN1:1<(N:ℝ):=by
      by_contra! H
      have HE:(N:ℝ)=1:=le_antisymm H hNR
      rw [HE,Real.log_one] at hBig
      linarith
    have H:=actual_curve_large_lower n N hN1 hBig Z hRep hDim
    have hLe:curveCriticalConstant (n+1)*Real.log (2+(N:ℝ))≤curveLogConstant (n+1)*Real.log (N:ℝ):=by
      have H1:curveCriticalConstant (n+1)≤curveLogConstant (n+1)/2:=min_le_left _ _
      have H2:Real.log (2+(N:ℝ))≤2*Real.log (N:ℝ):=by linarith [hLog.2]
      have H3:0≤curveLogConstant (n+1)/2:=by positivity [curveLogConstant_pos (Nat.succ_pos n)]
      calc _≤(curveLogConstant (n+1)/2)*Real.log (2+(N:ℝ)):=mul_le_mul_of_nonneg_right H1 hLog.1.le
           _≤(curveLogConstant (n+1)/2)*(2*Real.log (N:ℝ)):=mul_le_mul_of_nonneg_left H2 H3
           _=_:=by ring
    exact ⟨(ENNReal.ofReal_le_ofReal hLe).trans H.1,(ENNReal.ofReal_le_ofReal hLe).trans H.2⟩
  · have H:=actual_projective_grid_rate n 1 1 (by norm_num) Z hRep hDim (p:=2) (by norm_num)
    have hLe:curveCriticalConstant (n+1)*Real.log (2+(N:ℝ))≤lowerDimensionConstant (n+1) 1 2:=by
      have H1:curveCriticalConstant (n+1)≤lowerDimensionConstant (n+1) 1 2/102:=min_le_right _ _
      have H2:Real.log (2+(N:ℝ))≤102:=by linarith [hLog.2]
      have H3:0≤lowerDimensionConstant (n+1) 1 2/102:=(div_pos (lowerDimensionConstant_pos (Nat.succ_pos n) (by norm_num)) (by norm_num)).le
      calc _≤(lowerDimensionConstant (n+1) 1 2/102)*Real.log (2+(N:ℝ)):=mul_le_mul_of_nonneg_right H1 hLog.1.le
           _≤(lowerDimensionConstant (n+1) 1 2/102)*102:=mul_le_mul_of_nonneg_left H2 H3
           _=_:=by ring
    have H1:ENNReal.ofReal (lowerDimensionConstant (n+1) 1 2)≤worstSubsetNorm Z 1 lineMaximal 2:=by simpa using H.1
    have H2:ENNReal.ofReal (lowerDimensionConstant (n+1) 1 2)≤worstSubsetNorm Z 1 lineHilbertMaximal 2:=by simpa using H.2.1
    exact ⟨(ENNReal.ofReal_le_ofReal hLe).trans (H1.trans (worstSubsetNorm_mono Z hN _ _)),
      (ENNReal.ofReal_le_ofReal hLe).trans (H2.trans (worstSubsetNorm_mono Z hN _ _))⟩

end
end R604
