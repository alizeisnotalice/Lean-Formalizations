module
public import R587.ActualCircleVariance
@[expose] public section
noncomputable section
namespace R587
open Set MeasureTheory Complex
open scoped ENNReal

theorem circleWaveVariance_small {δ h s:ℝ}(hδ:0<δ)(hδ1:δ≤1/2)(hh:0<h)(hh1:h≤1/100)
    (hs:2*h≤|s|)(hs2:|s|≤4*h):
    circleWaveVariance δ s hδ (by linarith)≤256*δ^3/h^2:=by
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
  have hI:Integrable (fun z:Circle=>(‖W z‖^2-1)^2) circleProbability:=
    ((W.continuous.norm.pow 2).sub continuous_const |>.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA:Integrable (fun z:Circle=>‖A z‖^2) circleProbability:=
    (A.continuous.norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB:Integrable (fun z:Circle=>‖B z‖^2) circleProbability:=
    (B.continuous.norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H:=integral_mono hI ((hA.add hB).const_mul (64*δ^2/h^2)) hp
  change (∫z,(‖W z‖^2-1)^2 ∂circleProbability)≤∫z,(64*δ^2/h^2)*(‖A z‖^2+‖B z‖^2) ∂circleProbability at H
  rw [integral_const_mul,integral_add hA hB,circleWave_mass,circleWaveReverse_mass] at H
  exact (circleWaveVariance_centered_bound δ s hδ h1).trans (H.trans_eq (by ring))

theorem circleWaveVariance_near_point {δ κ s θ:ℝ}(hδ:0<δ)(hδ1:δ≤1/2)
    (hκ:0<κ)(hκ1:κ≤1/64)(hs:|s|≤κ*δ)(hθ:|θ|≤κ*δ):
    1≤(‖circleNormalizedWave δ s hδ (by linarith) (Circle.exp θ)‖^2-1)^2:=by
  let z:=Circle.exp θ
  let h1:δ≤1:=by linarith
  let A:=circleWave δ s hδ h1 z
  let B:=circleWaveReverse δ s hδ h1 z
  have ha:toeplitzPhase s*(z:ℂ)=toeplitzPhase (s+θ):=by
    rw [←toeplitzPhase_mul_add]
    congr 1
    simp [z,Circle.coe_exp,toeplitzPhase,mul_comm]
  have hb:toeplitzPhase s*((z⁻¹:Circle):ℂ)=toeplitzPhase (s-θ):=by
    rw [sub_eq_add_neg,←toeplitzPhase_mul_add]
    congr 1
    rw [Circle.coe_inv,toeplitzPhase_neg,Complex.star_def]
    simp [z,Circle.coe_exp,toeplitzPhase,←Complex.exp_conj,Complex.exp_neg,mul_comm]
  have hA:‖A+2‖≤4*κ:=by
    change ‖blaschkeWave δ (toeplitzPhase s*(z:ℂ))+2‖≤_
    rw [ha]
    refine (blaschkeWave_near hδ h1 (toeplitzPhase_norm _)).trans ?_
    have hCh:=toeplitzPhase_chord (s+θ)
    have hST:|s+θ|≤2*κ*δ:=(abs_add_le s θ).trans (by linarith)
    apply (div_le_iff₀ hδ).mpr
    linarith [hCh.trans hST]
  have hB:‖B+2‖≤4*κ:=by
    change ‖blaschkeWave δ (toeplitzPhase s*((z⁻¹:Circle):ℂ))+2‖≤_
    rw [hb]
    refine (blaschkeWave_near hδ h1 (toeplitzPhase_norm _)).trans ?_
    have hCh:=toeplitzPhase_chord (s-θ)
    have hST:|s-θ|≤2*κ*δ:=by
      rw [sub_eq_add_neg]
      exact (abs_add_le s (-θ)).trans (by rw [abs_neg];linarith)
    apply (div_le_iff₀ hδ).mpr
    linarith [hCh.trans hST]
  have hW:‖circleWavePair δ s hδ h1 z+3‖≤8*κ:=by
    change ‖1+A+B+3‖≤_
    rw [show (1:ℂ)+A+B+3=(A+2)+(B+2) by ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hLower:2≤‖circleWavePair δ s hδ h1 z‖:=by
    have H:=norm_sub_le (circleWavePair δ s hδ h1 z+3) (circleWavePair δ s hδ h1 z)
    rw [add_sub_cancel_left] at H
    have hthree:‖(3:ℂ)‖=3:=by norm_num
    rw [hthree] at H
    linarith
  have hN:2≤‖circleNormalizedWave δ s hδ h1 z‖^2:=by
    rw [circleNormalizedWave_sq]
    apply (le_div_iff₀ (circleWaveNormSq_pos δ)).mpr
    unfold circleWaveNormSq
    nlinarith [mul_nonneg hδ.le (show 0≤1/2-δ by linarith),norm_nonneg (circleWavePair δ s hδ h1 z)]
  change 1≤(‖circleNormalizedWave δ s hδ h1 z‖^2-1)^2
  nlinarith

theorem circleWaveVariance_large {δ κ s:ℝ}(hδ:0<δ)(hδ1:δ≤1/2)
    (hκ:0<κ)(hκ1:κ≤1/64)(hs:|s|≤κ*δ):
    κ*δ/(2*Real.pi)≤circleWaveVariance δ s hδ (by linarith):=by
  let h1:δ≤1:=by linarith
  let V:=circleNormalizedWave δ s hδ h1
  let f:C(Circle,ℝ):=⟨fun z=>(‖V z‖^2-1)^2, (V.continuous.norm.pow 2 |>.sub continuous_const).pow 2⟩
  change _≤∫z,f z ∂circleProbability
  rw [circleProbability_real_integral,←div_eq_inv_mul]
  have hc:Continuous (fun θ:ℝ=>f (Circle.exp θ)):=f.continuous.comp Circle.exp.continuous
  have hInt:=hc.intervalIntegrable (μ:=volume) 0 (2*Real.pi)
  have hκδ:0<κ*δ:=mul_pos hκ hδ
  have hκδ':κ*δ≤2*Real.pi:=by nlinarith [Real.pi_gt_three,mul_nonneg hκ.le (sub_nonneg.mpr hδ1)]
  apply (div_le_div_iff_of_pos_right (by positivity:0<2*Real.pi)).mpr
  rw [intervalIntegral.integral_of_le (by positivity:0≤2*Real.pi)]
  have H:∫ θ in Ioc 0 (κ*δ), (1:ℝ) ≤ ∫ θ in Ioc 0 (κ*δ),f (Circle.exp θ):=by
    apply setIntegral_mono_on (integrable_const _) (hInt.1.mono_set (Ioc_subset_Ioc_right hκδ')) measurableSet_Ioc
    intro θ ht
    exact circleWaveVariance_near_point hδ hδ1 hκ hκ1 hs (by rw [abs_of_nonneg ht.1.le];exact ht.2)
  have H':(∫ θ in Ioc 0 (κ*δ),f (Circle.exp θ))≤∫ θ in Ioc 0 (2*Real.pi),f (Circle.exp θ):=
    setIntegral_mono_set hInt.1 (ae_of_all _ (fun θ=>sq_nonneg _)) (ae_of_all _ (Ioc_subset_Ioc_right hκδ'))
  have HH:=H.trans H'
  have HH' : κ*δ≤(∫ θ in Ioc 0 (2*Real.pi),f (Circle.exp θ)) ∧ 0≤(∫ θ in Ioc 0 (2*Real.pi),f (Circle.exp θ)):=by
    simpa [setIntegral_const,Real.volume_Ioc,ENNReal.toReal_ofReal hκδ.le] using HH
  exact HH'.1

end R587
