module
public import R532.ActualCFJLZLocalDualBound
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset FourierTransform Filter LineDeriv
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology ComplexConjugate InnerProductSpace
set_option maxHeartbeats 1000000

def localTailL2 (q:LinePacket)(X₀ R:ℝ):FrequencyL2:=
  (((𝓕⁻ q:LinePacket).memLp 2 (by norm_num) volume).indicator
    (actualSpatialWindow_measurable X₀ R).compl.nullMeasurableSet).toLp
    ((actualSpatialWindow X₀ R)ᶜ.indicator (𝓕⁻ q:LinePacket))

theorem localTailL2_ae (q:LinePacket)(X₀ R:ℝ):
    (localTailL2 q X₀ R:ℝ → ℂ)=ᵐ[volume](actualSpatialWindow X₀ R)ᶜ.indicator (𝓕⁻ q:LinePacket):=
  MemLp.coeFn_toLp _

theorem localTailL2_energy (q:LinePacket)(X₀ R:ℝ):
    ‖localTailL2 q X₀ R‖^2=∫ξ in (actualSpatialWindow X₀ R)ᶜ,‖𝓕⁻ q ξ‖^2:=by
  rw [frequencyL2_norm_sq]
  have he:(fun ξ=>‖localTailL2 q X₀ R ξ‖^2)=ᵐ[volume]
      (actualSpatialWindow X₀ R)ᶜ.indicator (fun ξ=>‖𝓕⁻ q ξ‖^2):=by
    filter_upwards [localTailL2_ae q X₀ R] with ξ hξ
    rw [hξ]
    by_cases hx:ξ ∈ actualSpatialWindow X₀ R <;> simp [hx]
  rw [integral_congr_ae he,integral_indicator (actualSpatialWindow_measurable _ _).compl]

theorem actualPhaseEvolution_localized_error_le (φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ)(m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)
    (z:Plane)(h:FrequencyL2)(hSup:∀ᵐ ξ∂volume,ξ ∈ Icc (-(1/2):ℝ) (1/2)∨h ξ=0)(X₀ R:ℝ):
    ‖actualPhaseEvolution φ h m z-actualPhaseEvolution φ (actualLocalizedFrequency h X₀ R) m z‖ ≤ 
      ‖localTailL2 (localDualPacket φ hφ m hm z) X₀ R‖*‖h‖/(2*Real.pi):=by
  rw [actualPhaseEvolution_localized_error φ hφ m hm z h hSup X₀ R,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  let q:=localDualPacket φ hφ m hm z
  have he:(∫ξ in (actualSpatialWindow X₀ R)ᶜ,conj (𝓕⁻ q ξ)*(𝓕⁻ h:FrequencyL2) ξ)=
      inner ℂ (localTailL2 q X₀ R) (𝓕⁻ h:FrequencyL2):=by
    rw [MeasureTheory.L2.inner_def,←integral_indicator (actualSpatialWindow_measurable _ _).compl]
    apply integral_congr_ae
    filter_upwards [localTailL2_ae q X₀ R] with ξ hξ
    rw [hξ,RCLike.inner_apply']
    by_cases hx:ξ ∈ actualSpatialWindow X₀ R <;> simp [hx]
  rw [he]
  apply div_le_div_of_nonneg_right _ (by positivity [Real.pi_pos])
  have hNorm:‖(𝓕⁻ h:FrequencyL2)‖=‖h‖:=by
    have HH:=Lp.norm_fourier_eq (𝓕⁻ h:FrequencyL2)
    rwa [fourier_fourierInv_eq,eq_comm] at HH
  rw [←hNorm]
  exact norm_inner_le_norm _ _

theorem local_tail_geometry {K k e X X₀ y:ℝ}(hK:1 ≤ K)(hk:1 ≤ k)(he:0 ≤ e)
    (hX:|X-X₀| ≤ k^2)(hy:y∉actualSpatialWindow X₀ (2*K^e*k^2)):
    K^e*k^2 ≤ 2*Real.pi*|y-X/(2*Real.pi)|:=by
  have hK0:0<K:=by linarith
  have hPos:0<2*Real.pi:=by positivity
  have hKpow:1 ≤ K^e:=Real.one_le_rpow hK he
  have hR:0 ≤ 2*K^e*k^2:=by positivity
  have hh:2*K^e*k^2< |2*Real.pi*y-X₀|:=by
    by_contra! h
    apply hy
    unfold actualSpatialWindow
    have H:=abs_le.mp h
    exact ⟨(div_le_iff₀ hPos).mpr (by linarith only [H.1,show y*(2*Real.pi)=2*Real.pi*y by ring]),
      (le_div_iff₀ hPos).mpr (by linarith only [H.2,show y*(2*Real.pi)=2*Real.pi*y by ring])⟩
  have H:=abs_sub_le (2*Real.pi*y) X X₀
  have hg:|2*Real.pi*y-X|=2*Real.pi*|y-X/(2*Real.pi)|:=by
    calc
      _=|2*Real.pi*(y-X/(2*Real.pi))|:=by congr 1;field_simp [Real.pi_ne_zero]
      _= _:=by rw [abs_mul,abs_of_pos hPos]
  have hg':|2*Real.pi*y-X|≥K^e*k^2:=by
    nlinarith only [H,hh,hX,mul_le_mul_of_nonneg_right hKpow (sq_nonneg k)]
  rwa [hg] at hg'

/-- Actual L² tail bound with exact physical support and actual
oscillatory cutoff, uniform in every admissible test m. -/
theorem actual_localization_far_error (e D M:ℝ)(he:0<e)(hD:0 ≤ D)(hM:0 ≤ M):
    ∃N:ℕ,∃C:ℝ,0 ≤ C∧∀(φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ)(m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)
      (K k:ℝ)(hK:1 ≤ K)(hk:1 ≤ k)(hkK:k ≤ K)(z:Plane)(X₀:ℝ)
      (hTime:|z.2| ≤ k^2)(hX:|z.1-X₀| ≤ k^2)
      (hMD:∀j ≤ N,∀x ∈ Icc (-1:ℝ) 1,‖iteratedDeriv j m x‖ ≤ D*k^j)
      (hP:∀x ∈ Icc (-1:ℝ) 1,∀j:ℕ,1 ≤ j → j ≤ N → |iteratedDeriv j φ x| ≤ M)
      (h:FrequencyL2)(hSup:∀ᵐ ξ∂volume,ξ ∈ Icc (-(1/2):ℝ) (1/2)∨h ξ=0),
      ‖actualPhaseEvolution φ h m z-
        actualPhaseEvolution φ (actualLocalizedFrequency h X₀ (2*K^e*k^2)) m z‖ ≤ C*K^(-100:ℝ)*‖h‖:=by
  obtain ⟨n,hn⟩:=exists_nat_gt (102/e)
  let N:=n+1
  have hN:1 ≤ N:=by unfold N;omega
  have hExp:102 ≤ e*((N:ℝ)-1):=by
    have H:102<(n:ℝ)*e:=(div_lt_iff₀ he).mp hn
    unfold N
    push_cast
    linarith
  obtain ⟨A,hA,hKernel⟩:=actual_local_dual_kernel_bound N D M hD hM
  let J:=∫y:ℝ,(1+‖y‖^2)^(-1:ℝ)
  have hJ:0 ≤ J:=integral_nonneg (fun _=>Real.rpow_nonneg (by positivity) _)
  let C:=Real.sqrt (2*A^2*J)/(2*Real.pi)
  refine ⟨N,C,by unfold C;positivity,?_⟩
  intro φ hφ m hm K k hK hk hkK z X₀ hTime hX hMD hP h hSup
  let R:=2*K^e*k^2
  let q:=localDualPacket φ hφ m hm z
  let tail:=localTailL2 q X₀ R
  let u:=fun y:ℝ=>y-z.1/(2*Real.pi)
  have hK0:0<K:=by linarith
  have hKpow:0<K^(-100:ℝ):=Real.rpow_pos_of_pos hK0 _
  have hπ:1 ≤ 2*Real.pi:=by linarith [Real.one_le_pi_div_two]
  have hPoint:∀y∉actualSpatialWindow X₀ R,‖𝓕⁻ q y‖^2 ≤ 
      (2*A^2*(K^(-100:ℝ))^2)*(1+‖u y‖^2)^(-1:ℝ):=by
    intro y hy
    have hFar:=local_tail_geometry hK hk he.le hX hy
    have hKpow':1 ≤ K^e*k^2:=one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hK he.le) (one_le_pow₀ hk)
    let L:=2*Real.pi*|u y|
    have hL:1 ≤ L:=hKpow'.trans hFar
    have hKer:=hKernel φ hφ m hm k z.2 hk hTime hMD hP (u y)
    have hs:𝓕⁻ q y=𝓕⁻ (localDualPacket φ hφ m hm (0,z.2)) (u y):=
      localDualPacket_inv_shift φ hφ m hm z y
    rw [←hs] at hKer
    have hB:=local_kernel_tail_pointwise hK hk hkK he hA (norm_nonneg (𝓕⁻ q y)) hN hExp hFar hKer
    change L*‖𝓕⁻ q y‖ ≤ A*K^(-100:ℝ) at hB
    have hLL:1+‖u y‖^2 ≤ 2*L^2:=by
      have hBound:|u y| ≤ L:=by unfold L;simpa using mul_le_mul_of_nonneg_right hπ (abs_nonneg (u y))
      have hSq:=pow_le_pow_left₀ (abs_nonneg (u y)) hBound 2
      have hLs:1 ≤ L^2:=one_le_pow₀ hL
      rw [Real.norm_eq_abs]
      linarith
    have H:=pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ L) (norm_nonneg _)) hB 2
    rw [mul_pow] at H
    change L^2*‖𝓕⁻ q y‖^2≤(A*K^(-100:ℝ))^2 at H
    rw [mul_pow] at H
    rw [Real.rpow_neg_one]
    apply (le_div_iff₀ (by positivity :0<1+‖u y‖^2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hLL (sq_nonneg ‖𝓕⁻ q y‖),H]
  have hI:Integrable (fun y:ℝ=>(1+‖y‖^2)^(-1:ℝ)):=by
    have H:=integrable_rpow_neg_one_add_norm_sq (μ:=(volume:Measure ℝ)) (r:=2) (by simp)
    convert H using 1 <;> norm_num
  have hIU:Integrable (fun y:ℝ=>(1+‖u y‖^2)^(-1:ℝ)):=by
    unfold u
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume:Measure ℝ) (-(z.1/(2*Real.pi)))).integrable_comp_of_integrable hI
  have hInt:(∫y:ℝ,(1+‖u y‖^2)^(-1:ℝ))=J:=by
    unfold u J
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume:Measure ℝ) (-(z.1/(2*Real.pi)))).integral_comp
        (Homeomorph.addRight _).measurableEmbedding (fun y:ℝ=>(1+‖y‖^2)^(-1:ℝ))
  have hTailSq:‖tail‖^2 ≤ 2*A^2*(K^(-100:ℝ))^2*J:=by
    unfold tail
    rw [localTailL2_energy]
    let D':=2*A^2*(K^(-100:ℝ))^2
    have hD':0 ≤ D':=by positivity
    have hi:Integrable (fun y:ℝ=>D'*(1+‖u y‖^2)^(-1:ℝ)):=hIU.const_mul _
    calc
      _ ≤ ∫y in (actualSpatialWindow X₀ R)ᶜ,D'*(1+‖u y‖^2)^(-1:ℝ):=
        setIntegral_mono_on (((𝓕⁻ q:LinePacket).memLp 2 (by norm_num) volume).integrable_norm_pow (by decide : 2≠0)).integrableOn
          hi.integrableOn (actualSpatialWindow_measurable _ _).compl (fun y hy=>hPoint y hy)
      _ ≤ ∫y,D'*(1+‖u y‖^2)^(-1:ℝ):=setIntegral_le_integral hi (ae_of_all _ (fun _=>by positivity))
      _=_:=by rw [integral_const_mul,hInt]
  have hTail:‖tail‖ ≤ Real.sqrt (2*A^2*J)*K^(-100:ℝ):=by
    have he:(Real.sqrt (2*A^2*J)*K^(-100:ℝ))^2=2*A^2*(K^(-100:ℝ))^2*J:=by
      rw [mul_pow,Real.sq_sqrt (by positivity)];ring
    nlinarith only [hTailSq,he,norm_nonneg tail,show 0 ≤ Real.sqrt (2*A^2*J)*K^(-100:ℝ) by positivity]
  have H:=actualPhaseEvolution_localized_error_le φ hφ m hm z h hSup X₀ R
  apply H.trans
  calc
    _ ≤ (Real.sqrt (2*A^2*J)*K^(-100:ℝ))*‖h‖/(2*Real.pi):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTail (norm_nonneg _)) (by positivity)
    _=_:=by unfold C;ring

theorem actual_localization_far_error_fixed_order (N:ℕ) (hN:1≤N) (e D M:ℝ)(he:0<e)(hD:0 ≤ D)(hM:0 ≤ M)
    (hExp:102≤e*((N:ℝ)-1)):
    ∃C:ℝ,0 ≤ C∧∀(φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ)(m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)
      (K k:ℝ)(hK:1 ≤ K)(hk:1 ≤ k)(hkK:k ≤ K)(z:Plane)(X₀:ℝ)
      (hTime:|z.2| ≤ k^2)(hX:|z.1-X₀| ≤ k^2)
      (hMD:∀j ≤ N,∀x ∈ Icc (-1:ℝ) 1,‖iteratedDeriv j m x‖ ≤ D*k^j)
      (hP:∀x ∈ Icc (-1:ℝ) 1,∀j:ℕ,1 ≤ j → j ≤ N → |iteratedDeriv j φ x| ≤ M)
      (h:FrequencyL2)(hSup:∀ᵐ ξ∂volume,ξ ∈ Icc (-(1/2):ℝ) (1/2)∨h ξ=0),
      ‖actualPhaseEvolution φ h m z-
        actualPhaseEvolution φ (actualLocalizedFrequency h X₀ (2*K^e*k^2)) m z‖ ≤ C*K^(-100:ℝ)*‖h‖:=by
  obtain ⟨A,hA,hKernel⟩:=actual_local_dual_kernel_bound N D M hD hM
  let J:=∫y:ℝ,(1+‖y‖^2)^(-1:ℝ)
  have hJ:0 ≤ J:=integral_nonneg (fun _=>Real.rpow_nonneg (by positivity) _)
  let C:=Real.sqrt (2*A^2*J)/(2*Real.pi)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro φ hφ m hm K k hK hk hkK z X₀ hTime hX hMD hP h hSup
  let R:=2*K^e*k^2
  let q:=localDualPacket φ hφ m hm z
  let tail:=localTailL2 q X₀ R
  let u:=fun y:ℝ=>y-z.1/(2*Real.pi)
  have hK0:0<K:=by linarith
  have hKpow:0<K^(-100:ℝ):=Real.rpow_pos_of_pos hK0 _
  have hπ:1 ≤ 2*Real.pi:=by linarith [Real.one_le_pi_div_two]
  have hPoint:∀y∉actualSpatialWindow X₀ R,‖𝓕⁻ q y‖^2 ≤ 
      (2*A^2*(K^(-100:ℝ))^2)*(1+‖u y‖^2)^(-1:ℝ):=by
    intro y hy
    have hFar:=local_tail_geometry hK hk he.le hX hy
    have hKpow':1 ≤ K^e*k^2:=one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hK he.le) (one_le_pow₀ hk)
    let L:=2*Real.pi*|u y|
    have hL:1 ≤ L:=hKpow'.trans hFar
    have hKer:=hKernel φ hφ m hm k z.2 hk hTime hMD hP (u y)
    have hs:𝓕⁻ q y=𝓕⁻ (localDualPacket φ hφ m hm (0,z.2)) (u y):=
      localDualPacket_inv_shift φ hφ m hm z y
    rw [←hs] at hKer
    have hB:=local_kernel_tail_pointwise hK hk hkK he hA (norm_nonneg (𝓕⁻ q y)) hN hExp hFar hKer
    change L*‖𝓕⁻ q y‖ ≤ A*K^(-100:ℝ) at hB
    have hLL:1+‖u y‖^2 ≤ 2*L^2:=by
      have hBound:|u y| ≤ L:=by unfold L;simpa using mul_le_mul_of_nonneg_right hπ (abs_nonneg (u y))
      have hSq:=pow_le_pow_left₀ (abs_nonneg (u y)) hBound 2
      have hLs:1 ≤ L^2:=one_le_pow₀ hL
      rw [Real.norm_eq_abs]
      linarith
    have H:=pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ L) (norm_nonneg _)) hB 2
    rw [mul_pow] at H
    change L^2*‖𝓕⁻ q y‖^2≤(A*K^(-100:ℝ))^2 at H
    rw [mul_pow] at H
    rw [Real.rpow_neg_one]
    apply (le_div_iff₀ (by positivity :0<1+‖u y‖^2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hLL (sq_nonneg ‖𝓕⁻ q y‖),H]
  have hI:Integrable (fun y:ℝ=>(1+‖y‖^2)^(-1:ℝ)):=by
    have H:=integrable_rpow_neg_one_add_norm_sq (μ:=(volume:Measure ℝ)) (r:=2) (by simp)
    convert H using 1 <;> norm_num
  have hIU:Integrable (fun y:ℝ=>(1+‖u y‖^2)^(-1:ℝ)):=by
    unfold u
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume:Measure ℝ) (-(z.1/(2*Real.pi)))).integrable_comp_of_integrable hI
  have hInt:(∫y:ℝ,(1+‖u y‖^2)^(-1:ℝ))=J:=by
    unfold u J
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right (volume:Measure ℝ) (-(z.1/(2*Real.pi)))).integral_comp
        (Homeomorph.addRight _).measurableEmbedding (fun y:ℝ=>(1+‖y‖^2)^(-1:ℝ))
  have hTailSq:‖tail‖^2 ≤ 2*A^2*(K^(-100:ℝ))^2*J:=by
    unfold tail
    rw [localTailL2_energy]
    let D':=2*A^2*(K^(-100:ℝ))^2
    have hD':0 ≤ D':=by positivity
    have hi:Integrable (fun y:ℝ=>D'*(1+‖u y‖^2)^(-1:ℝ)):=hIU.const_mul _
    calc
      _ ≤ ∫y in (actualSpatialWindow X₀ R)ᶜ,D'*(1+‖u y‖^2)^(-1:ℝ):=
        setIntegral_mono_on (((𝓕⁻ q:LinePacket).memLp 2 (by norm_num) volume).integrable_norm_pow (by decide : 2≠0)).integrableOn
          hi.integrableOn (actualSpatialWindow_measurable _ _).compl (fun y hy=>hPoint y hy)
      _ ≤ ∫y,D'*(1+‖u y‖^2)^(-1:ℝ):=setIntegral_le_integral hi (ae_of_all _ (fun _=>by positivity))
      _=_:=by rw [integral_const_mul,hInt]
  have hTail:‖tail‖ ≤ Real.sqrt (2*A^2*J)*K^(-100:ℝ):=by
    have he:(Real.sqrt (2*A^2*J)*K^(-100:ℝ))^2=2*A^2*(K^(-100:ℝ))^2*J:=by
      rw [mul_pow,Real.sq_sqrt (by positivity)];ring
    nlinarith only [hTailSq,he,norm_nonneg tail,show 0 ≤ Real.sqrt (2*A^2*J)*K^(-100:ℝ) by positivity]
  have H:=actualPhaseEvolution_localized_error_le φ hφ m hm z h hSup X₀ R
  apply H.trans
  calc
    _ ≤ (Real.sqrt (2*A^2*J)*K^(-100:ℝ))*‖h‖/(2*Real.pi):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTail (norm_nonneg _)) (by positivity)
    _=_:=by unfold C;ring

end R532.CFJLZSelection
