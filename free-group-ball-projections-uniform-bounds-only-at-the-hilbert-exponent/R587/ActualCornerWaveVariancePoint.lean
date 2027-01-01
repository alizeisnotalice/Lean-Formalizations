module
public import R587.ActualCornerWaveScalarContinuity
@[expose] public section
noncomputable section
namespace R587
open Set MeasureTheory Complex

theorem cornerTwoWave_small_point {δ h s:ℝ}(hδ:0<δ)(hδ1:δ≤1/2)(hh:0<h)(hh1:h≤1/100)
    (hs:2*h≤|s|)(hs2:|s|≤4*h)(η:ℝ):
    (‖cornerTwoWave δ s η‖^2-1)^2≤(64*δ^2/h^2)*(‖cornerUsefulPlus δ s η‖^2+‖cornerUsefulMinus δ s η‖^2):=by
  let h1:δ≤1:=by linarith
  let W:=circleWavePair δ s hδ h1
  let A:=circleWave δ s hδ h1
  let B:=circleWaveReverse δ s hδ h1
  have hp:∀z:Circle,(‖W z‖^2-1)^2≤(64*δ^2/h^2)*(‖A z‖^2+‖B z‖^2):=by
    intro z
    have H:=circleWavePair_point δ s hδ h1 z
    change ‖W z‖^2-1=2*(A z*star (B z)).re at H
    have hAn:0≤‖A z‖:=norm_nonneg _
    have hBn:0≤‖B z‖:=norm_nonneg _
    have h₀:((A z*star (B z)).re)^2≤‖A z‖^2*‖B z‖^2:=by
      have H:=Complex.abs_re_le_norm (A z*star (B z))
      rw [norm_mul,norm_star] at H
      calc
        _=|(A z*star (B z)).re|^2:=(sq_abs _).symm
        _≤(‖A z‖*‖B z‖)^2:=pow_le_pow_left₀ (abs_nonneg _) H 2
        _=_:=by ring
    have hAt:‖A z‖*‖1-toeplitzPhase s*(z:ℂ)‖≤4*δ:=blaschkeWave_chord_le hδ hδ1 (by
      rw [norm_mul,toeplitzPhase_norm,Circle.norm_coe,mul_one])
    have hBt:‖B z‖*‖1-toeplitzPhase s*((z⁻¹:Circle):ℂ)‖≤4*δ:=blaschkeWave_chord_le hδ hδ1 (by
      rw [norm_mul,toeplitzPhase_norm,Circle.norm_coe,mul_one])
    have hC:‖A z‖*h≤4*δ ∨ ‖B z‖*h≤4*δ:=
      (circleWave_separated_chord hh hh1 hs hs2 z).imp
        (fun hc=>(mul_le_mul_of_nonneg_left hc hAn).trans hAt)
        (fun hc=>(mul_le_mul_of_nonneg_left hc hBn).trans hBt)
    rw [H]
    calc
      _≤4*(‖A z‖^2*‖B z‖^2):=by nlinarith
      _≤(64*δ^2/h^2)*(‖A z‖^2+‖B z‖^2):=by
        rcases hC with hA|hB
        · have hAsq:=pow_le_pow_left₀ hAn ((le_div_iff₀ hh).mpr hA) 2
          rw [div_pow,mul_pow] at hAsq
          have H:=mul_le_mul_of_nonneg_right hAsq (sq_nonneg ‖B z‖)
          calc
            _≤4*((4^2*δ^2/h^2)*‖B z‖^2):=mul_le_mul_of_nonneg_left H (by norm_num)
            _=_-(64*δ^2/h^2)*‖A z‖^2:=by ring
            _≤_:=sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg _))
        · have hBsq:=pow_le_pow_left₀ hBn ((le_div_iff₀ hh).mpr hB) 2
          rw [div_pow,mul_pow] at hBsq
          have H:=mul_le_mul_of_nonneg_left hBsq (sq_nonneg ‖A z‖)
          calc
            _≤4*(‖A z‖^2*(4^2*δ^2/h^2)):=mul_le_mul_of_nonneg_left H (by norm_num)
            _=_-(64*δ^2/h^2)*‖B z‖^2:=by ring
            _≤_:=sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg _))
  simpa only [cornerTwoWave,cornerUsefulPlus_circle hδ h1,cornerUsefulMinus_circle hδ h1,W,A,B,
    circleWavePair,ContinuousMap.add_apply,ContinuousMap.one_apply] using hp (Circle.exp η)

theorem cornerTwoWave_near {δ κ s η:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hκ:0<κ)
    (hs:|s|≤κ*δ)(hη:|η|≤κ*δ):
    ‖cornerTwoWave δ s η+3‖≤8*κ:=by
  let A:=cornerUsefulPlus δ s η
  let B:=cornerUsefulMinus δ s η
  have hA:‖A+2‖≤4*κ:=by
    change ‖blaschkeWave δ (toeplitzPhase (s+η))+2‖≤_
    refine (blaschkeWave_near hδ hδ1 (toeplitzPhase_norm _)).trans ?_
    have hCh:=toeplitzPhase_chord (s+η)
    have hST:|s+η|≤2*κ*δ:=(abs_add_le s η).trans (by linarith)
    apply (div_le_iff₀ hδ).mpr
    linarith [hCh.trans hST]
  have hB:‖B+2‖≤4*κ:=by
    change ‖blaschkeWave δ (toeplitzPhase (s-η))+2‖≤_
    refine (blaschkeWave_near hδ hδ1 (toeplitzPhase_norm _)).trans ?_
    have hCh:=toeplitzPhase_chord (s-η)
    have hST:|s-η|≤2*κ*δ:=by
      rw [sub_eq_add_neg]
      exact (abs_add_le s (-η)).trans (by rw [abs_neg];linarith)
    apply (div_le_iff₀ hδ).mpr
    linarith [hCh.trans hST]
  change ‖1+A+B+3‖≤_
  rw [show (1:ℂ)+A+B+3=(A+2)+(B+2) by ring]
  exact (norm_add_le _ _).trans (by linarith)

theorem cornerWaveV_small_point {σ h:ℝ}(hσ:0≤σ)(hσh:σ≤h^2)(hh:0<h)(hh1:h≤1/1000)
    (t tj θ:ℝ)(hs:2*h≤|t-tj|)(hs2:|t-tj|≤4*h)(hθ:θ∈Ioo 0 Real.pi):
    (‖cornerWaveVScalar σ (h^2) (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)‖^2-1)^2≤
      2000000000*h^4+3000000*h^2*(‖cornerUsefulPlus (h^2) (t-tj) (θ-Real.pi/2)‖^2+
        ‖cornerUsefulMinus (h^2) (t-tj) (θ-Real.pi/2)‖^2):=by
  let δ:=h^2
  let A:=‖cornerUsefulPlus δ (t-tj) (θ-Real.pi/2)‖
  let B:=‖cornerUsefulMinus δ (t-tj) (θ-Real.pi/2)‖
  let Z:=cornerTwoWave δ (t-tj) (θ-Real.pi/2)
  let V:=cornerWaveVScalar σ δ (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)
  have hδ:0<δ:=by unfold δ;positivity
  have hδ1:δ≤1/16:=by unfold δ;nlinarith
  have hσδ:σ≤δ:=hσh
  have H:=actual_cornerWaveV_error hσ hσδ hδ hδ1 hh (by linarith) t tj θ hs2 hθ
  change ‖V-Z‖≤2000*δ+48*h*(A+B) at H
  obtain ⟨hA,hB⟩:=cornerUseful_norm δ (t-tj) (θ-Real.pi/2) hδ (by linarith)
  change A≤2 at hA
  change B≤2 at hB
  have hZ:=cornerTwoWave_norm δ (t-tj) (θ-Real.pi/2) hδ (by linarith)
  change ‖Z‖≤5 at hZ
  have hE:‖V-Z‖≤1:=by
    have H':48*h*(A+B)≤48*h*4:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have H'':δ≤h/1000:=by unfold δ;nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
    linarith
  have hV:‖V‖≤6:=by
    have H':=norm_sub_norm_le V Z
    linarith
  have hDiff:|‖V‖^2-‖Z‖^2|≤11*‖V-Z‖:=by
    rw [show ‖V‖^2-‖Z‖^2=(‖V‖-‖Z‖)*(‖V‖+‖Z‖) by ring,abs_mul,abs_of_nonneg (show 0≤‖V‖+‖Z‖ by positivity)]
    have HH:=mul_le_mul (abs_norm_sub_norm_le V Z) (show ‖V‖+‖Z‖≤11 by linarith) (show 0≤‖V‖+‖Z‖ by positivity) (norm_nonneg (V-Z))
    linarith [HH]
  have hDiffSq:(‖V‖^2-‖Z‖^2)^2≤121*‖V-Z‖^2:=by
    have H':=pow_le_pow_left₀ (abs_nonneg _) hDiff 2
    rw [sq_abs,mul_pow] at H'
    norm_num at H'
    exact H'
  have hErr:‖V-Z‖^2≤8000000*δ^2+9216*δ*(A^2+B^2):=by
    have h1:=pow_le_pow_left₀ (norm_nonneg _) H 2
    have h2:(2000*δ+48*h*(A+B))^2≤2*(2000*δ)^2+2*(48*h*(A+B))^2:=by
      nlinarith [sq_nonneg (2000*δ-48*h*(A+B))]
    have h3:2*(48*h*(A+B))^2≤9216*δ*(A^2+B^2):=by
      unfold δ
      nlinarith [mul_nonneg (sq_nonneg h) (sq_nonneg (A-B))]
    exact h1.trans (h2.trans (by linarith))
  have hSmall:=cornerTwoWave_small_point hδ (by linarith) hh (by linarith) hs hs2 (θ-Real.pi/2)
  change (‖Z‖^2-1)^2≤(64*δ^2/h^2)*(A^2+B^2) at hSmall
  have hEq:64*δ^2/h^2=64*δ:=by unfold δ;field_simp <;> ring
  rw [hEq] at hSmall
  change (‖V‖^2-1)^2≤_
  have h4:(‖V‖^2-1)^2≤2*(‖Z‖^2-1)^2+2*(‖V‖^2-‖Z‖^2)^2:=by
    nlinarith [sq_nonneg ((‖Z‖^2-1)-(‖V‖^2-‖Z‖^2))]
  have h5:=mul_le_mul_of_nonneg_left hErr (by norm_num:0≤(121:ℝ))
  have hNonneg:0≤δ*(A^2+B^2):=by positivity
  have hPow:h^4=δ^2:=by unfold δ;ring
  rw [hPow]
  change _≤2000000000*δ^2+3000000*δ*(A^2+B^2)
  linarith [sq_nonneg δ]

theorem cornerWaveV_near_point {σ h κ:ℝ}(hσ:0≤σ)(hσh:σ≤h^2)(hh:0<h)(hh1:h≤1/1000)
    (hκ:0<κ)(hκ1:κ≤1/64)(t tj θ:ℝ)(hs:|t-tj|≤κ*h^2)
    (hη:|θ-Real.pi/2|≤κ*h^2)(hθ:θ∈Ioo 0 Real.pi):
    1≤(‖cornerWaveVScalar σ (h^2) (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)‖^2-1)^2:=by
  let δ:=h^2
  let Z:=cornerTwoWave δ (t-tj) (θ-Real.pi/2)
  let V:=cornerWaveVScalar σ δ (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)
  have hδ:0<δ:=by unfold δ;positivity
  have hδ1:δ≤1/16:=by unfold δ;nlinarith
  have hst:|t-tj|≤4*h:=by nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hκ1)]
  have H:=actual_cornerWaveV_error hσ hσh hδ hδ1 hh (by linarith) t tj θ hst hθ
  change ‖V-Z‖≤_ at H
  obtain ⟨hA,hB⟩:=cornerUseful_norm δ (t-tj) (θ-Real.pi/2) hδ (by linarith)
  have H':48*h*(‖cornerUsefulPlus δ (t-tj) (θ-Real.pi/2)‖+‖cornerUsefulMinus δ (t-tj) (θ-Real.pi/2)‖)≤48*h*4:=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hErr:‖V-Z‖≤1/2:=by
    have H'':δ≤h/1000:=by unfold δ;nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
    linarith
  have hZ:‖Z+3‖≤8*κ:=cornerTwoWave_near hδ (by linarith) hκ hs hη
  have hV:‖V+3‖≤1:=by
    rw [show V+3=(V-Z)+(Z+3) by ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hNorm:2≤‖V‖:=by
    have H:=norm_sub_le (V+3) V
    rw [add_sub_cancel_left,Complex.norm_ofNat] at H
    linarith
  change 1≤(‖V‖^2-1)^2
  have hSq:2≤‖V‖^2:=by nlinarith [norm_nonneg V]
  nlinarith

end R587
