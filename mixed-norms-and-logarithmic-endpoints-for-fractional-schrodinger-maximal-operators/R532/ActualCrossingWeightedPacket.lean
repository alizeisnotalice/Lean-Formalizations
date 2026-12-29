module
public import R532.ActualCrossingDyadicCutoff
public import R532.ActualDiagonalLPWeightedFinal

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualCrossingWeightedFrequency (s:ℝ)(j:ℕ)(g:SchwartzMap ℝ ℂ)(ξ:ℝ):ℂ:=
  ((((2:ℝ)^j)^s:ℝ):ℂ)*actualCrossingDyadicCutoff (2*Real.pi*ξ/(2:ℝ)^j)*
    ((actualJapanese (2*Real.pi*ξ)^(-s):ℝ):ℂ)*(𝓕 g) ξ

theorem actualCrossingWeightedFrequency_smooth (s:ℝ)(j:ℕ)(g:SchwartzMap ℝ ℂ):
    ContDiff ℝ ∞ (actualCrossingWeightedFrequency s j g):=by
  unfold actualCrossingWeightedFrequency
  have hJ:ContDiff ℝ ∞ (fun x=>actualJapanese x^(-s)):=
    actualJapanese_smooth.rpow_const_of_ne (fun x=>(zero_lt_one.trans_le (actualJapanese_ge_one x)).ne')
  exact (((contDiff_const.mul (actualCrossingDyadicCutoff_smooth.comp ((contDiff_const.mul contDiff_id).div_const _))).mul
    (Complex.ofRealCLM.contDiff.comp (hJ.comp (contDiff_const.mul contDiff_id)))).mul ((𝓕 g).smooth (⊤:ℕ∞)))

theorem actualCrossingWeightedFrequency_compact (s:ℝ)(j:ℕ)(g:SchwartzMap ℝ ℂ):
    HasCompactSupport (actualCrossingWeightedFrequency s j g):=by
  let N:ℝ:=2^j
  have hN:0<N:=by dsimp[N];positivity
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= -2*N) (b:=2*N))
  intro ξ hξ
  have hcut:actualCrossingDyadicCutoff (2*Real.pi*ξ/N)≠0:=by
    intro hz;apply hξ;simp [actualCrossingWeightedFrequency,N,hz]
  have H:|2*Real.pi*ξ/N|≤9/5:=(actualCrossingDyadicCutoff_nonzero hcut).2
  rw [abs_div,abs_of_pos hN,abs_mul,abs_of_nonneg (show 0≤2*Real.pi by positivity)] at H
  have H':2*Real.pi*|ξ|≤(9/5)*N:=(div_le_iff₀ hN).mp H
  have hA:|ξ|≤2*Real.pi*|ξ|:=by
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three]))
  have hX:|ξ|≤2*N:=by linarith
  exact ⟨by linarith [(abs_le.mp hX).1],(abs_le.mp hX).2⟩

def actualCrossingWeightedPacket (s:ℝ)(j:ℕ)(g:SchwartzMap ℝ ℂ):SchwartzMap ℝ ℂ:=
  𝓕⁻ ((actualCrossingWeightedFrequency_compact s j g).toSchwartzMap (actualCrossingWeightedFrequency_smooth s j g))

theorem actualCrossingWeightedPacket_fourier (s:ℝ)(j:ℕ)(g:SchwartzMap ℝ ℂ)(ξ:ℝ):
    actualEndpointFourier (actualCrossingWeightedPacket s j g) ξ=
      ((((2:ℝ)^j)^s:ℝ):ℂ)*actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)*
      ((actualJapanese ξ^(-s):ℝ):ℂ)*actualEndpointFourier g ξ:=by
  unfold actualEndpointFourier actualCrossingWeightedPacket
  rw [FourierTransform.fourier_fourierInv_eq]
  change actualCrossingWeightedFrequency s j g (ξ/(2*Real.pi))=_
  unfold actualCrossingWeightedFrequency
  rw [show 2*Real.pi*(ξ/(2*Real.pi))=ξ by field_simp [Real.pi_ne_zero]]

theorem actualCrossingWeight_eq (s ξ:ℝ):
    diagonalWeight 1 1 (-s/2) ξ=((actualJapanese ξ^(-s):ℝ):ℂ):=by
  unfold diagonalWeight diagonalWeightBase actualJapanese
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity : 0≤1+ξ^2)]
  norm_num
  congr 1
  ring

theorem actualCrossingWeightedPacket_normalized (s:ℝ)(j:ℕ)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    diagonalSmoothProjection (diagonalDyadicInverseWeight actualCrossingDyadicCutoff 1 s j)
      ((fractionalNormalizedPacket g 1 zero_lt_one).toLp 2 volume) x=
      fractionalNormalizedPacket (actualCrossingWeightedPacket s j g) 1 zero_lt_one x:=by
  let G:=fractionalNormalizedPacket g 1 zero_lt_one
  let F:=fractionalNormalizedPacket (actualCrossingWeightedPacket s j g) 1 zero_lt_one
  have hEq:physicalFrequencyCutoff (G.toLp 2 volume)
    (diagonalDyadicInverseWeight actualCrossingDyadicCutoff 1 s j)=ᵐ[volume] ((𝓕 F:SchwartzMap ℝ ℂ):ℝ→ℂ):=by
    unfold physicalFrequencyCutoff
    rw [SchwartzMap.toLp_fourier_eq]
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 G) (by norm_num:(2:ℝ≥0∞)≠0) volume] with ξ hξ
    rw [hξ]
    dsimp only [F,G]
    rw [fractionalNormalizedPacket_fourier,fractionalNormalizedPacket_fourier]
    simp only [Complex.ofReal_one,one_mul]
    rw [angularFourier_endpoint_eq,angularFourier_endpoint_eq,actualCrossingWeightedPacket_fourier,
      diagonalDyadicInverseWeight_exact,diagonalDyadicSymbol,actualCrossingWeight_eq,Complex.real_smul]
    ring
  unfold diagonalSmoothProjection
  change 𝓕⁻ (physicalFrequencyCutoff (G.toLp 2 volume) _) x=F x
  rw [Real.fourierInv_congr_ae hEq,SchwartzMap.fourierInv_coe,FourierTransform.fourierInv_fourier_eq]

theorem actualCrossingNormalized_power (p:ℝ)(hp:0<p)(g:SchwartzMap ℝ ℂ):
    (∫⁻x,‖fractionalNormalizedPacket g 1 zero_lt_one x‖ₑ^p)=
      ENNReal.ofReal ((2*Real.pi)^(p-1))*(∫⁻x,‖g x‖ₑ^p):=by
  let G:=fractionalNormalizedPacket g 1 zero_lt_one
  have H:MemLp g (ENNReal.ofReal p) volume:=g.memLp _ (ENNReal.ofReal_ne_zero_iff.mpr hp) volume
  have HG:MemLp G (ENNReal.ofReal p) volume:=G.memLp _ (ENNReal.ofReal_ne_zero_iff.mpr hp) volume
  have hg:Integrable (fun x=>‖g x‖^p):=by
    have h:=H.norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp.le,memLp_one_iff_integrable] using h
  have hG:Integrable (fun x=>‖G x‖^p):=by
    have h:=HG.norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp.le,memLp_one_iff_integrable] using h
  have hM:∫x,‖G x‖^p=(2*Real.pi)^(p-1)*(∫x,‖g x‖^p):=by
    have H:=fractionalNormalizedPacket_mass g 1 p zero_lt_one
    unfold physicalPMass at H
    rw [mul_one] at H
    refine (integral_congr_ae ?_).trans H
    filter_upwards [SchwartzMap.coeFn_toLp G (by norm_num:(2:ℝ≥0∞)≠0) volume] with x hx
    rw [hx]
  have hEq(f:ℝ→ℂ): (fun x=>‖f x‖ₑ^p)=(fun x=>ENNReal.ofReal (‖f x‖^p)):=by
    funext x
    rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  change (∫⁻x,‖G x‖ₑ^p)=_
  rw [hEq G,hEq g,←ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ fun _=>Real.rpow_nonneg (norm_nonneg _) _),
    ←ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _=>Real.rpow_nonneg (norm_nonneg _) _),
    hM,ENNReal.ofReal_mul (Real.rpow_nonneg Real.two_pi_pos.le _)]

theorem actualCrossingWeightedPacket_LP {p:ℝ}(hp:2≤p)(s:ℝ):
    ∃K:ℝ≥0∞,K≠⊤∧∀(n:ℕ)(g:SchwartzMap ℝ ℂ),
      (∑j:Fin n,∫⁻x,‖actualCrossingWeightedPacket s j.val g x‖ₑ^p)≤K*(∫⁻x,‖g x‖ₑ^p):=by
  obtain ⟨K,hK,H⟩:=diagonalWeighted_family_LP actualCrossingDyadicCutoff actualCrossingDyadicCutoff_smooth
    actualCrossingDyadicCutoff_support (b:=1) zero_lt_one s p hp
  refine ⟨K,hK,fun n g=>?_⟩
  let G:=fractionalNormalizedPacket g 1 zero_lt_one
  have hN:=H n (G.toLp 2 volume)
  have hp0:0<p:=by linarith
  have hG:(∫⁻x,‖(G.toLp 2 volume:ActualL2) x‖ₑ^p)=∫⁻x,‖G x‖ₑ^p:=by
    apply lintegral_congr_ae
    filter_upwards [SchwartzMap.coeFn_toLp G (by norm_num:(2:ℝ≥0∞)≠0) volume] with x hx
    rw [hx]
  rw [hG,actualCrossingNormalized_power p hp0 g] at hN
  have he(j:Fin n)(x:ℝ):diagonalSmoothProjection (diagonalDyadicInverseWeight actualCrossingDyadicCutoff 1 s j.val) (G.toLp 2 volume) x=
      fractionalNormalizedPacket (actualCrossingWeightedPacket s j.val g) 1 zero_lt_one x:=
    actualCrossingWeightedPacket_normalized s j.val g x
  simp_rw [he,actualCrossingNormalized_power p hp0] at hN
  rw [←Finset.mul_sum,←mul_assoc,mul_comm K, mul_assoc] at hN
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos Real.two_pi_pos _))
    ENNReal.ofReal_ne_top).mp (by simpa only [mul_comm] using hN)

end
end R532
