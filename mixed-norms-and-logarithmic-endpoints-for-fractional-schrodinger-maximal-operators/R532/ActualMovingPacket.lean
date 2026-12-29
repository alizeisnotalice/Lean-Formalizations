module
public import R532.ActualFocusingFinal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMoving_packet_power {p:ℝ}(hp:1<p)(d:ℝ):
    ∃C:ℝ≥0∞,C≠⊤∧∀j:ℕ,∀g:SchwartzMap ℝ ℂ,
      (∫⁻x,‖actualCrossingWeightedPacket d j g x‖ₑ^p)≤C*(∫⁻x,‖g x‖ₑ^p):=by
  obtain ⟨D,hD,L,hL,H⟩:=diagonalWeightedCutoff_kernel_bound actualCrossingDyadicCutoff
    actualCrossingDyadicCutoff_smooth actualCrossingDyadicCutoff_support (b:=1) zero_lt_one (-d/2)
  refine ⟨(ENNReal.ofReal L)^p,ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top,?_⟩
  intro j g
  let a:ℝ:=((2:ℝ)^j)⁻¹
  have ha:a∈Ioc (0:ℝ) 1:=⟨by unfold a;positivity,inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
  let χ:=diagonalDyadicInverseWeight actualCrossingDyadicCutoff 1 d j
  have hχs:ContDiff ℝ ∞ χ:=diagonalDyadicSymbol_smooth _ (diagonalWeightedCutoff_smooth _ actualCrossingDyadicCutoff_smooth ha.1 1 (-d/2)) j
  have hχc:HasCompactSupport χ:=diagonalDyadicSymbol_compact _ (diagonalWeightedCutoff_support _ actualCrossingDyadicCutoff_support a 1 (-d/2)) j
  let K:=𝓕⁻ χ
  let Q:SchwartzMap ℝ ℂ:=hχc.toSchwartzMap hχs
  have hK:K=(𝓕⁻ Q:SchwartzMap ℝ ℂ):=by unfold K;rw [←SchwartzMap.fourierInv_coe];rfl
  have hKI:Integrable K:=by rw [hK];exact (𝓕⁻ Q).integrable
  have hKm:Measurable K:=by rw [hK];exact (𝓕⁻ Q).continuous.measurable
  have hL₁:(∫x,‖K x‖)≤L:=(diagonalDyadicSymbol_kernel _ j).le.trans (H a ha).2
  have hL₂:(∫⁻x,‖K x‖ₑ)≤ENNReal.ofReal L:=by
    rw [←ofReal_integral_norm_eq_lintegral_enorm hKI]
    exact ENNReal.ofReal_le_ofReal hL₁
  let G:=fractionalNormalizedPacket g 1 zero_lt_one
  let F:=fractionalNormalizedPacket (actualCrossingWeightedPacket d j g) 1 zero_lt_one
  have he(x:ℝ):F x=∫y,K (x-y)*G y:=by
    rw [←actualCrossingWeightedPacket_normalized d j g x]
    change (𝓕⁻ (fun ξ=>χ ξ*(𝓕 (G.toLp 2 volume):LineL2) ξ)) x=_
    rw [lineSmooth_convolution χ hχc hχs]
    apply integral_congr_ae
    filter_upwards [G.coeFn_toLp (p:=2) (by norm_num) volume] with y hy
    rw [hy]
  have hP:=lineConvolution_young K G hKm G.continuous.measurable hp
  simp_rw [←he] at hP
  have hN:(∫⁻x,‖F x‖ₑ^p)≤(ENNReal.ofReal L)^p*(∫⁻x,‖G x‖ₑ^p):=
    hP.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hL₂ (by linarith)) _)
  have hp0:0<p:=by linarith
  change (∫⁻x,‖fractionalNormalizedPacket (actualCrossingWeightedPacket d j g) 1 zero_lt_one x‖ₑ^p)≤
    (ENNReal.ofReal L)^p*(∫⁻x,‖fractionalNormalizedPacket g 1 zero_lt_one x‖ₑ^p) at hN
  rw [actualCrossingNormalized_power p hp0,actualCrossingNormalized_power p hp0,←mul_assoc,mul_comm ((ENNReal.ofReal L)^p),mul_assoc] at hN
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos Real.two_pi_pos _)) ENNReal.ofReal_ne_top).mp hN

theorem actualMoving_packet_norm {p:ℝ}(hp:1<p)(d:ℝ):
    ∃C>0,∀j:ℕ,∀g:SchwartzMap ℝ ℂ,
      eLpNorm (actualCrossingWeightedPacket d j g) (ENNReal.ofReal p) volume≤
      ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume:=by
  obtain ⟨K,hK,H⟩:=actualMoving_packet_power hp d
  let C:=K^(1/p)
  have hC:C≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hK
  refine ⟨1+C.toReal,by positivity,?_⟩
  intro j g
  have hp0:0<p:=by linarith
  have H':=(ENNReal.rpow_le_rpow (H j g) (by positivity:0≤1/p))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at H'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top (actualCrossingWeightedPacket d j g).continuous.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top g.continuous.aestronglyMeasurable,ENNReal.toReal_ofReal hp0.le]
  refine H'.trans (mul_le_mul_left ?_ _)
  change C≤ENNReal.ofReal (1+C.toReal)
  exact (le_of_eq (ENNReal.ofReal_toReal hC).symm).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- Actual spectral transport, independent of whether d is positive
or negative; the normalization factor is exact. -/
theorem actualMoving_packet_observe (α s S t x:ℝ)(j:ℕ)(g:SchwartzMap ℝ ℂ):
    ((2:ℝ)^j)^(S-s) • actualEndpointMultiplier α S 0 0 0 t x (actualCrossingWeightedPacket (s-S) j g)=
      actualCrossingCutoffMultiplier α s (fun ξ=>actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)) t x g:=by
  unfold actualEndpointMultiplier actualCrossingCutoffMultiplier
  rw [Complex.real_smul,←mul_div_assoc,←integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    dsimp only
    rw [actualCrossingWeightedPacket_fourier]
    unfold actualFractionalPhysicalRayIntegrand actualLogWeight
    simp only [Real.rpow_zero,mul_one,div_one,one_mul]
    let N:ℝ:=(2:ℝ)^j
    have hN:0<N:=by unfold N;positivity
    have hJ:0<actualJapanese ξ:=zero_lt_one.trans_le (actualJapanese_ge_one ξ)
    have hA:((N^(S-s):ℝ):ℂ)*((N^(s-S):ℝ):ℂ)=1:=by
      rw [←Complex.ofReal_mul,←Real.rpow_add hN,show S-s+(s-S)=0 by ring,Real.rpow_zero,Complex.ofReal_one]
    have hB:((actualJapanese ξ^(-S):ℝ):ℂ)*((actualJapanese ξ^(-(s-S)):ℝ):ℂ)=((actualJapanese ξ^(-s):ℝ):ℂ):=by
      rw [←Complex.ofReal_mul,←Real.rpow_add hJ,show -S+ -(s-S)= -s by ring]
    change _=_
    calc
      _=(((N^(S-s):ℝ):ℂ)*((N^(s-S):ℝ):ℂ))*(((actualJapanese ξ^(-S):ℝ):ℂ)*((actualJapanese ξ^(-(s-S)):ℝ):ℂ))*
        actualCrossingDyadicCutoff (ξ/N)*actualPhaseExp (fun y=>x*y+t*|y|^α) ξ*actualEndpointFourier g ξ:=by unfold N;ring
      _=_:=by rw [hA,hB,one_mul];ring

theorem actualMoving_partial_eq {α s:ℝ}(hα:0<α)(hs:0<s)(n:ℕ)(t x:ℝ)(g:SchwartzMap ℝ ℂ):
    actualCrossingHighPartial α s n t x g=
      ∑j∈Finset.range n,actualCrossingCutoffMultiplier α s (fun ξ=>actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)) t x g:=by
  let F:=fun ξ=>actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ*actualEndpointFourier g ξ
  have hF:=actualCrossingRay_integrable hα hs t x g
  have hInt(j:ℕ):Integrable (fun ξ=>actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)*F ξ):=by
    apply (hF.norm.const_mul 2).mono'
    · exact (actualCrossingDyadicCutoff_smooth.continuous.comp (continuous_id.div_const ((2:ℝ)^j))).aestronglyMeasurable.mul hF.aestronglyMeasurable
    · exact ae_of_all _ fun ξ=>by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [actualCrossingLowCutoff_norm (ξ/(2:ℝ)^j),actualCrossingLowCutoff_norm (2*(ξ/(2:ℝ)^j))])) (norm_nonneg _)
  unfold actualCrossingHighPartial actualCrossingCutoffMultiplier
  simp_rw [mul_assoc]
  rw [←Finset.sum_div]
  congr 1
  change (∫ξ,(actualCrossingLowCutoff (2*ξ/(2:ℝ)^n)-actualCrossingLowCutoff (2*ξ))*F ξ)=
    ∑j∈Finset.range n,∫ξ,actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)*F ξ
  rw [←integral_finsetSum _ (fun j _=>hInt j)]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by dsimp only;rw [←actualCrossingDyadic_sum n ξ,Finset.sum_mul]

end
end R532
