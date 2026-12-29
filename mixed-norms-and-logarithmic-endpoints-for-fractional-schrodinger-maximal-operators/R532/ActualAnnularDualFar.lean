module
public import R532.ActualAnnularFarKernel
public import R532.ActualCFJLZLocalTailL2

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal BigOperators Classical FourierTransform SchwartzMap ContDiff Topology Interval ComplexConjugate
noncomputable section

/-- Exact inverse Fourier dual packet equals the conjugate of the
angular oscillatory integral at the literal spatial offset X−2πy. -/
theorem localDualPacket_far_identity (φ:ℝ→ℝ)(hφ:ContDiff ℝ ∞ φ)(z:Plane)(y:ℝ):
    ‖𝓕⁻ (localDualPacket φ hφ (fun _=>1) contDiff_const z) y‖=
      ‖∫ξ in (-1:ℝ)..1,localFrequencyCutoff ξ*actualPhaseExp (fun ξ=>(z.1-2*Real.pi*y)*ξ+z.2*φ ξ) ξ‖:=by
  rw[lineFourierInv_integral]
  let F:=fun ξ=>localFrequencyCutoff ξ*actualPhaseExp (fun ξ=>(z.1-2*Real.pi*y)*ξ+z.2*φ ξ) ξ
  have he:(fun ξ=>linePhase ξ y*localDualPacket φ hφ (fun _=>1) contDiff_const z ξ)=fun ξ=>conj (F ξ):=by
    funext ξ
    unfold F linePhase actualPhaseExp
    rw[localDualPacket_apply,localDualAmplitude]
    unfold localFrequencyCutoff
    simp only[map_mul,Complex.conj_ofReal,map_one,mul_one,←Complex.exp_conj,map_mul,Complex.conj_I,map_neg]
    rw[←mul_assoc,mul_comm (Complex.exp _),mul_assoc,←Complex.exp_add]
    congr 2
    push_cast;ring
  rw[he,integral_conj,Complex.norm_conj,intervalIntegral.integral_of_le (by norm_num: (-1:ℝ)≤1)]
  congr 1
  rw[←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    by_cases hξ:ξ∈Ioc (-1:ℝ) 1
    · rw[indicator_of_mem hξ]
    · have H:localFrequencyCutoff ξ=0:=by
        by_contra! h
        have h':actualLocalCutoff ξ≠0:=fun hh=>h (by simp [localFrequencyCutoff,hh])
        have H:=actualLocalCutoff_support h'
        exact hξ ⟨by linarith[H.1],by linarith[H.2]⟩
      rw[indicator_of_notMem hξ]
      simp[F,H]

/-- Genuine physical window localization error, with only a fixed
multiple of the time scale, no growing K^ε factor. -/
theorem annular_localization_far_error (C:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤C j):
    ∃M≥0,∀φ:ℝ→ℝ,∀hφ:ContDiff ℝ ∞ φ,ActualCFJLZPhaseClass C c φ→
      ∀R≥1,∀z:Plane,∀X₀:ℝ,|z.1-X₀|≤R→|z.2|≤R→
      ∀h:FrequencyL2,(∀ᵐ ξ∂volume,ξ∈Icc (-(1/2):ℝ) (1/2)∨h ξ=0)→
      ‖actualPhaseEvolution φ h (fun _=>1) z-
      actualPhaseEvolution φ (actualLocalizedFrequency h X₀ ((2+2*max 1 (C 1))*R)) (fun _=>1) z‖≤
      M*R^(-20:ℝ)*‖h‖:=by
  obtain ⟨M,hM,hKer⟩:=annular_far_kernel 21 C c hC
  let J:=∫y:ℝ,(1+‖y‖^2)^(-1:ℝ)
  have hJ:0≤J:=integral_nonneg fun _=>Real.rpow_nonneg (by positivity) _
  refine ⟨Real.sqrt (2*M^2*J)/(2*Real.pi),by positivity,?_⟩
  intro φ hφ hPhase R hR z X₀ hx ht h hSup
  let Rad:ℝ:=(2+2*max 1 (C 1))*R
  let q:=localDualPacket φ hφ (fun _=>1) contDiff_const z
  let tail:=localTailL2 q X₀ Rad
  let u:=fun y:ℝ=>y-z.1/(2*Real.pi)
  have hπ:1≤2*Real.pi:=by linarith[Real.two_le_pi]
  have hπ0:0<2*Real.pi:=Real.two_pi_pos
  have hR0:0<R:=by linarith
  have hPoint(y:ℝ)(hy:y∉actualSpatialWindow X₀ Rad):
      ‖𝓕⁻ q y‖^2≤(2*M^2*(R^(-20:ℝ))^2)*(1+‖u y‖^2)^(-1:ℝ):=by
    have hFar:Rad< |2*Real.pi*y-X₀|:=by
      by_contra! H
      apply hy
      unfold actualSpatialWindow
      exact ⟨(div_le_iff₀ hπ0).mpr (by linarith[(abs_le.mp H).1]),(le_div_iff₀ hπ0).mpr (by linarith[(abs_le.mp H).2])⟩
    let L:=|z.1-2*Real.pi*y|
    have hL: L=2*Real.pi*|u y|:=by unfold L u;rw[←abs_sub_comm,show 2*Real.pi*y-z.1=2*Real.pi*(y-z.1/(2*Real.pi)) by field_simp [Real.pi_ne_zero],abs_mul,abs_of_pos hπ0]
    have hLT: Rad≤L+R:=by
      have H:=abs_sub_le (2*Real.pi*y) z.1 X₀
      rw[abs_sub_comm (2*Real.pi*y) z.1] at H
      dsimp[L];linarith
    have hM1:1≤max 1 (C 1):=le_max_left _ _
    have hLR:R≤L:=by dsimp[Rad] at hLT;nlinarith[mul_le_mul_of_nonneg_right hM1 hR0.le]
    have hLT':2*max 1 (C 1)*|z.2|≤L:=by
      dsimp[Rad] at hLT
      nlinarith[mul_le_mul_of_nonneg_left ht (show 0≤2*max 1 (C 1) by positivity)]
    have HK:=hKer φ hPhase (z.1-2*Real.pi*y) z.2 (hR0.trans_le hLR) hLT'
    rw[←localDualPacket_far_identity φ hφ z y] at HK
    change L^21*‖𝓕⁻ q y‖≤M at HK
    have hB:L*‖𝓕⁻ q y‖≤M*R^(-20:ℝ):=by
      rw[Real.rpow_neg hR0.le];norm_num
      have H:=pow_le_pow_left₀ hR0.le hLR 20
      have H': R^20*(L*‖𝓕⁻ q y‖)≤M:=
        (mul_le_mul_of_nonneg_right H (by positivity:0≤L*‖𝓕⁻ q y‖)).trans (by convert HK using 1;ring)
      rw[←div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hR0 20)).mpr (by simpa [mul_comm] using H')
    have hLL:1+‖u y‖^2≤2*L^2:=by
      have H:|u y|≤L:=by rw[hL];exact le_mul_of_one_le_left (abs_nonneg _) hπ
      have HS:=pow_le_pow_left₀ (abs_nonneg _) H 2
      have HL:1≤L^2:=one_le_pow₀ (hR.trans hLR)
      rw[Real.norm_eq_abs]
      linarith
    have H:=pow_le_pow_left₀ (by positivity:0≤L*‖𝓕⁻ q y‖) hB 2
    rw[mul_pow,mul_pow] at H
    rw[Real.rpow_neg_one]
    apply (le_div_iff₀ (by positivity:0<1+‖u y‖^2)).mpr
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
  have hTailSq:‖tail‖^2 ≤ 2*M^2*(R^(-20:ℝ))^2*J:=by
    unfold tail
    rw[localTailL2_energy]
    let D':=2*M^2*(R^(-20:ℝ))^2
    have hi:Integrable (fun y:ℝ=>D'*(1+‖u y‖^2)^(-1:ℝ)):=hIU.const_mul _
    calc
      _ ≤ ∫y in (actualSpatialWindow X₀ Rad)ᶜ,D'*(1+‖u y‖^2)^(-1:ℝ):=
        setIntegral_mono_on (((𝓕⁻ q:LinePacket).memLp 2 (by norm_num) volume).integrable_norm_pow (by decide : 2≠0)).integrableOn
          hi.integrableOn (actualSpatialWindow_measurable _ _).compl (fun y hy=>hPoint y hy)
      _ ≤ ∫y,D'*(1+‖u y‖^2)^(-1:ℝ):=setIntegral_le_integral hi (ae_of_all _ (fun _=>by positivity))
      _=_:=by rw[integral_const_mul,hInt]
  have hTail:‖tail‖≤Real.sqrt (2*M^2*J)*R^(-20:ℝ):=by
    have he:(Real.sqrt (2*M^2*J)*R^(-20:ℝ))^2=2*M^2*(R^(-20:ℝ))^2*J:=by rw[mul_pow,Real.sq_sqrt (by positivity)];ring
    nlinarith only[hTailSq,he,norm_nonneg tail,show 0≤Real.sqrt (2*M^2*J)*R^(-20:ℝ) by positivity]
  have H:=actualPhaseEvolution_localized_error_le φ hφ (fun _=>1) contDiff_const z h hSup X₀ Rad
  exact H.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTail (norm_nonneg _)) hπ0.le).trans_eq (by ring))
end
end R532.CFJLZSelection
