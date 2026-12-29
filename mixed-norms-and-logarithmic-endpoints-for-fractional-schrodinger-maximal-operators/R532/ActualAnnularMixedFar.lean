module
public import R532.ActualAnnularGlobalFar
public import R532.ActualAnnularMixedWeightedHolder

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical FourierTransform SchwartzMap ContDiff Topology ComplexConjugate InnerProductSpace Interval
noncomputable section
set_option maxHeartbeats 2000000

theorem mixed_general_far_integral (C:ℕ→ℝ)(c p:ℝ)(hp:1<p)(hC:∀j,0≤C j)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hK:HasCompactSupport χ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    ∃M≥0,∀φ:ℝ→ℝ,∀hφ:ActualCFJLZPhaseClass C c φ,∀R≥1,∀X:ℝ,∀z:Plane,
      |z.1-X|≤R/2→|z.2|≤R→∀Q≥cubicRetainFactor C,∀f:LineL2,MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)→
      ‖actualPhaseEvolution φ (physicalFrequencyCutoff f χ) (fun _=>1) z-
        actualPhaseEvolution φ (physicalFrequencyCutoff (cubicGlobalRetain f X (Q*R)) χ) (fun _=>1) z‖
      ≤ M*R^(-3-1/p)*(∫y,cubicFarWeight R X y*‖f y‖^p)^(1/p):=by
  obtain ⟨M,hM,hPoint⟩:=cubic_general_far_point C c hC χ hχ hK hBand
  let J:=∫y,cubicWeightBase y
  have hJ:0≤J:=integral_nonneg fun y=>by unfold cubicWeightBase;positivity
  refine ⟨(M/(2*Real.pi))*(J/(2*Real.pi))^(1-1/p),by positivity,?_⟩
  intro φ hφ R hR X z hx ht Q hQ f hf
  have hR0:0<R:=by linarith
  let P:=generalDualPacket (phaseExtension φ) (phaseExtension_smooth hφ.smooth) χ hχ hK z
  let w:=cubicFarWeight R X
  let V:=∫y,w y*‖f y‖^p
  have hV:0≤V:=integral_nonneg fun y=>mul_nonneg (cubicFarWeight_nonneg _ _ _) (by positivity)
  obtain ⟨hI,hInt⟩:=cubicFarWeight_integral R X hR0
  obtain ⟨hWI,hW3,hH⟩:=mixed_weighted_holder w (cubicFarWeight_measurable _ _) (cubicFarWeight_nonneg _ _) (cubicFarWeight_le_one _ _) hI f p hp hf
  rw[hInt] at hH
  change (∫y,w y*‖f y‖)≤(R/(2*Real.pi)*J)^(1-1/p)*V^(1/p) at hH
  have hQm:MeasurableSet (actualSpatialWindow X (Q*R))ᶜ:=(actualSpatialWindow_measurable _ _).compl
  have hP:MemLp (fun y=>conj (𝓕⁻ P y)) 2 volume:=by
    apply ((𝓕⁻ P:LinePacket).memLp 2 (by norm_num) volume).norm.mono'
    · exact (Complex.continuous_conj.comp (𝓕⁻ P:LinePacket).continuous).aestronglyMeasurable
    · simp[Complex.norm_conj]
  have hProd:Integrable (fun y=>conj (𝓕⁻ P y)*f y):=hP.integrable_mul (Lp.memLp f)
  have hB:‖∫y in (actualSpatialWindow X (Q*R))ᶜ,conj (𝓕⁻ P y)*f y‖≤M*R^(-4:ℝ)*(∫y,w y*‖f y‖):=by
    calc
      _≤∫y in (actualSpatialWindow X (Q*R))ᶜ,‖conj (𝓕⁻ P y)*f y‖:=norm_integral_le_integral_norm _
      _≤∫y in (actualSpatialWindow X (Q*R))ᶜ,M*R^(-4:ℝ)*(w y*‖f y‖):=by
        apply setIntegral_mono_on hProd.norm.integrableOn (hWI.const_mul _).integrableOn hQm
        intro y hy
        rw[norm_mul,Complex.norm_conj]
        have H:=mul_le_mul_of_nonneg_right (hPoint φ hφ R hR X z hx ht Q hQ y hy) (norm_nonneg (f y))
        exact H.trans_eq (by unfold w;ring)
      _≤∫y,M*R^(-4:ℝ)*(w y*‖f y‖):=setIntegral_le_integral (hWI.const_mul _) (ae_of_all _ fun y=>by positivity[cubicFarWeight_nonneg R X y])
      _=_:=integral_const_mul _ _
  rw[generalPhaseEvolution_far_pair C c φ hφ χ hχ hK hBand z f X (Q*R),norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  change ‖∫y in (actualSpatialWindow X (Q*R))ᶜ,conj (𝓕⁻ P y)*f y‖/(2*Real.pi)≤_
  apply (div_le_div_of_nonneg_right hB Real.two_pi_pos.le).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH (show 0≤M*R^(-4:ℝ) by positivity)) Real.two_pi_pos.le).trans_eq
  rw[show R/(2*Real.pi)*J=R*(J/(2*Real.pi)) by ring,Real.mul_rpow hR0.le (by positivity)]
  rw[show (-3-1/p:ℝ)=(-4)+(1-1/p) by ring,Real.rpow_add hR0]
  ring

end
end R532
