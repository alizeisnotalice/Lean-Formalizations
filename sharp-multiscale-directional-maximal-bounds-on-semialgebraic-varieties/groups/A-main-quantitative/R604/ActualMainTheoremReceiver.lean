module
public import R604.ActualHilbertProjectiveReceiver
public import R604.ActualInterpolationRates
public import R604.ActualPlaneSection13Lower
public import R604.ActualPlaneSection13Upper
public import R604.ActualSection11SharpLower
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_main_upper_uniform (n:ℕ)
    (hH:∀k:ℕ,∃M:ℕ,1≤M∧∀D N:ℕ,2≤D→1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      worstSubsetNorm Z N lineHilbertMaximal 2≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N)):
    ∃M:ℕ,1≤M∧∀D k N:ℕ,2≤D→1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      worstSubsetNorm Z N lineMaximal 2≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N) ∧
      worstSubsetNorm Z N lineHilbertMaximal 2≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N):=by
  let I:=Fin (n+2)
  have hL:∀i:I,∃M:ℕ,1≤M∧∀D N:ℕ,2≤D→1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D i.val Z→
      worstSubsetNorm Z N lineMaximal 2≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi i.val N):=by
    intro i
    obtain ⟨M,hM,H⟩:=actual_line_positive_l2_upper n i.val
    exact ⟨M,hM,fun D N hD hN Z hZ=>H hD hN hZ⟩
  choose L hL0 hLL using hL
  choose H hH0 hHH using (fun i:I=>hH i.val)
  let M:=1+∑i:I,(L i+H i)
  refine ⟨M,by dsimp[M];omega,?_⟩
  intro D k N hD hN Z hZ
  have hk:k≤n+1:=realDimensionEq_le_ambient hZ.2.2.2
  let i:I:=⟨k,by omega⟩
  have hBoth:L i+H i≤M:=(Finset.single_le_sum (f:=fun i=>L i+H i) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans (by dsimp[M];omega)
  have hUp (Q:ℕ)(hQ:Q≤M):(Q:ℝ≥0∞)*(D:ℝ≥0∞)^Q*ENNReal.ofReal (directionalPhi k N)≤
      (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N):=
      mul_le_mul' (mul_le_mul' (by exact_mod_cast hQ) (pow_le_pow_right₀ (by exact_mod_cast (show 1≤D by omega)) hQ)) le_rfl
  exact ⟨(hLL i D N hD hN Z hZ).trans (hUp _ (by omega)),(hHH i D N hD hN Z hZ).trans (hUp _ (by omega))⟩

theorem actual_hilbert_p_upper_from_l2 (n k:ℕ)(hk:2≤k){p:ℝ}(hp:1<p)(hp2:p<2)
    (hU:∃M:ℕ,1≤M∧∀D N:ℕ,2≤D→1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      worstSubsetNorm Z N lineHilbertMaximal 2≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N)):
    ∃M:ℕ,1≤M∧∀D N:ℕ,2≤D→1≤N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      worstSubsetNorm Z N lineHilbertMaximal (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p 400000 ((M:ℝ)*(D:ℝ)^M))*
          ENNReal.ofReal ((N:ℝ)^((((k:ℝ)+1)/p-1)/k)):=by
  obtain ⟨M,hM,hUpper⟩:=hU
  refine ⟨M,hM,?_⟩
  intro D N hD hN Z hZ
  let B:ℝ:=(M:ℝ)*(D:ℝ)^M
  have hB:0<B:=by dsimp[B];positivity
  have hPhi:0<directionalPhi k N:=by
    simp [directionalPhi,show k≠0 by omega,show k≠1 by omega];positivity
  unfold worstSubsetNorm
  refine iSup_le fun V=>iSup_le fun hV=>iSup_le fun hCard=>?_
  have hL2:strongOperatorNorm 2 (lineHilbertMaximal V)≤ENNReal.ofReal (B*directionalPhi k N):=by
    have H:strongOperatorNorm 2 (lineHilbertMaximal V)≤worstSubsetNorm Z N lineHilbertMaximal 2:=by
      unfold worstSubsetNorm;exact le_iSup_of_le V (le_iSup_of_le hV (le_iSup_of_le hCard le_rfl))
    apply (H.trans (hUpper D N hD hN Z hZ)).trans_eq
    dsimp[B]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  have hV0:∀v∈V,v≠0:=fun v hv=>projectiveRep_ne_zero (hZ.2.1 v (hV hv))
  apply (actual_hilbert_strong_interpolation n V hV0 N hN hCard (mul_pos hB hPhi) hp hp2 hL2).trans_eq
  exact actual_interp_rate_factor hk hN hp hp2 (by norm_num) hB
end
end R604
