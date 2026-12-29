module
public import R532.ActualAnnularGlobalWeightedHolder

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical FourierTransform SchwartzMap ContDiff Topology ComplexConjugate InnerProductSpace Interval
noncomputable section
set_option maxHeartbeats 2000000

def cubicGlobalRetain (f:LineL2)(X R:ℝ):LineL2:=actualSpatialRetain (𝓕 f:LineL2) X R

theorem cubicGlobalRetain_ae (f:LineL2)(X R:ℝ):
    (cubicGlobalRetain f X R:ℝ→ℂ)=ᵐ[volume](actualSpatialWindow X R).indicator f:=by
  unfold cubicGlobalRetain
  simpa only[fourierInv_fourier_eq] using actualSpatialRetain_ae (𝓕 f:LineL2) X R

theorem cubicGlobalRetain_mem3 (f:LineL2)(hf:MemLp (f:ℝ→ℂ) 3)(X R:ℝ):MemLp (cubicGlobalRetain f X R:ℝ→ℂ) 3:=by
  have H:MemLp ((actualSpatialWindow X R).indicator (f:ℝ→ℂ)) 3 volume:=hf.indicator (actualSpatialWindow_measurable X R).nullMeasurableSet
  exact H.congr_norm (Lp.aestronglyMeasurable _) ((cubicGlobalRetain_ae f X R).symm.fun_comp norm)

theorem cubicGlobalRetain_mass (f:LineL2)(X R:ℝ):
    cubicInputMass (cubicGlobalRetain f X R)=∫y in actualSpatialWindow X R,‖f y‖^3:=by
  unfold cubicInputMass
  rw[←integral_indicator (actualSpatialWindow_measurable _ _)]
  apply integral_congr_ae
  filter_upwards[cubicGlobalRetain_ae f X R] with y hy
  rw[hy]
  by_cases h:y∈actualSpatialWindow X R <;> simp[h]

theorem cubicGlobalRetain_support (f:LineL2)(X R:ℝ):
    ∀ᵐy∂volume,y∈actualSpatialWindow X R∨cubicGlobalRetain f X R y=0:=by
  filter_upwards[cubicGlobalRetain_ae f X R] with y hy
  by_cases h:y∈actualSpatialWindow X R
  · exact Or.inl h
  · exact Or.inr (hy.trans (indicator_of_notMem h _))

theorem generalPhaseEvolution_extension (C:ℕ→ℝ)(c:ℝ)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)
    (χ:ℝ→ℂ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(z:Plane)(f:LineL2):
    actualPhaseEvolution (phaseExtension φ) (physicalFrequencyCutoff f χ) (fun _=>1) z=
      actualPhaseEvolution φ (physicalFrequencyCutoff f χ) (fun _=>1) z:=by
  unfold actualPhaseEvolution
  apply integral_congr_ae
  filter_upwards [] with ξ
  by_cases hξ:ξ∈Icc (-9/8:ℝ) (9/8)
  · have H:=phaseExtension_eq_nhds φ ((show |ξ|≤9/8 from abs_le.mpr ⟨by linarith[hξ.1],hξ.2⟩).trans_lt (by norm_num))
    simp[physicalPhaseDensity,H.eq_of_nhds]
  · simp[physicalPhaseDensity,physicalFrequencyCutoff,hBand ξ hξ]

theorem generalPhaseEvolution_far_pair (C:ℕ→ℝ)(c:ℝ)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hK:HasCompactSupport χ)
    (hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(z:Plane)(f:LineL2)(X R:ℝ):
    let Q:=generalDualPacket (phaseExtension φ) (phaseExtension_smooth hφ.smooth) χ hχ hK z
    actualPhaseEvolution φ (physicalFrequencyCutoff f χ) (fun _=>1) z-
      actualPhaseEvolution φ (physicalFrequencyCutoff (cubicGlobalRetain f X R) χ) (fun _=>1) z=
        (∫y in (actualSpatialWindow X R)ᶜ,conj (𝓕⁻ Q y)*f y)/(2*(Real.pi:ℂ)):=by
  let Q:=generalDualPacket (phaseExtension φ) (phaseExtension_smooth hφ.smooth) χ hχ hK z
  rw[←generalPhaseEvolution_extension C c φ hφ χ hBand z f,
    ←generalPhaseEvolution_extension C c φ hφ χ hBand z (cubicGlobalRetain f X R)]
  rw[generalPhaseEvolution_pair _ (phaseExtension_smooth hφ.smooth) χ hχ hK z f,
    generalPhaseEvolution_pair _ (phaseExtension_smooth hφ.smooth) χ hχ hK z (cubicGlobalRetain f X R),←sub_div]
  congr 1
  have hQ:MemLp (fun y=>conj (𝓕⁻ Q y)) 2 volume:=by
    apply ((𝓕⁻ Q:LinePacket).memLp 2 (by norm_num) volume).norm.mono'
    · exact (Complex.continuous_conj.comp (𝓕⁻ Q:LinePacket).continuous).aestronglyMeasurable
    · simp[Complex.norm_conj]
  have hInt(g:LineL2):Integrable (fun y=>conj (𝓕⁻ Q y)*g y):=hQ.integrable_mul (Lp.memLp g)
  rw[←integral_sub (hInt f) (hInt _),←integral_indicator (actualSpatialWindow_measurable _ _).compl]
  apply integral_congr_ae
  filter_upwards[cubicGlobalRetain_ae f X R] with y hy
  rw[hy]
  by_cases h:y∈actualSpatialWindow X R <;> simp[h,Q]

theorem cubic_general_far_point (C:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤C j)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hK:HasCompactSupport χ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    ∃M≥0,∀φ:ℝ→ℝ,∀hφ:ActualCFJLZPhaseClass C c φ,∀R≥1,∀X:ℝ,∀z:Plane,
      |z.1-X|≤R/2→|z.2|≤R→∀Q≥cubicRetainFactor C,∀y∉actualSpatialWindow X (Q*R),
      ‖𝓕⁻ (generalDualPacket (phaseExtension φ) (phaseExtension_smooth hφ.smooth) χ hχ hK z) y‖
      ≤ M*R^(-4:ℝ)*cubicFarWeight R X y:=by
  obtain ⟨M,hM,hKer⟩:=annular_general_far_kernel 4 C c hC χ hχ hBand
  refine ⟨5*M,by positivity,?_⟩
  intro φ hφ R hR X z hx ht Q hQ y hy
  let f:=phaseExtension φ
  let d:=|2*Real.pi*y-X|
  let L:=|z.1-2*Real.pi*y|
  have hR0:0<R:=by linarith
  have hFar:Q*R<d:=by
    by_contra! H
    apply hy
    unfold actualSpatialWindow
    exact ⟨(div_le_iff₀ Real.two_pi_pos).mpr (by linarith[(abs_le.mp H).1]),(le_div_iff₀ Real.two_pi_pos).mpr (by linarith[(abs_le.mp H).2])⟩
  have hDist:d≤L+R/2:=by
    have H:=abs_sub_le (2*Real.pi*y) z.1 X
    rw[abs_sub_comm (2*Real.pi*y) z.1] at H
    exact H.trans (add_le_add_right hx _)
  have hQ':2+2*max 1 (C 1)≤Q:=hQ
  have hLR:R≤L:=by
    nlinarith[mul_le_mul_of_nonneg_right hQ' hR0.le,mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (C 1)) hR0.le]
  have hLT:2*max 1 (C 1)*|z.2|≤L:=by
    nlinarith[mul_le_mul_of_nonneg_right hQ' hR0.le,mul_le_mul_of_nonneg_left ht (show 0≤2*max 1 (C 1) by positivity)]
  have hK0:=hKer φ hφ (z.1-2*Real.pi*y) z.2 (hR0.trans_le hLR) hLT
  have hEq:(∫ξ in (-2:ℝ)..2,χ ξ*actualPhaseExp (fun ξ=>(z.1-2*Real.pi*y)*ξ+z.2*f ξ) ξ)=
      ∫ξ in (-2:ℝ)..2,χ ξ*actualPhaseExp (fun ξ=>(z.1-2*Real.pi*y)*ξ+z.2*φ ξ) ξ:=by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    have h':ξ∈Icc (-2:ℝ) 2:=by simpa [uIcc_of_le (by norm_num: (-2:ℝ)≤2)] using hξ
    simp[actualPhaseExp,f,(phaseExtension_eq_nhds φ ((abs_le.mpr h').trans_lt (by norm_num))).eq_of_nhds]
  rw[←hEq,←generalDualPacket_far_identity f (phaseExtension_smooth hφ.smooth) χ hχ hK hBand z y] at hK0
  let q:=‖𝓕⁻ (generalDualPacket f (phaseExtension_smooth hφ.smooth) χ hχ hK z) y‖
  change L^4*q≤M at hK0
  have hdl:d≤2*L:=by linarith
  have hd2:d^2≤4*L^2:=by nlinarith[pow_le_pow_left₀ (abs_nonneg _) hdl 2]
  have hRL:R^2≤L^2:=pow_le_pow_left₀ hR0.le hLR 2
  have hR4:R^4*(1+((2*Real.pi*y-X)/R)^2)≤5*L^4:=by
    have he:R^4*(1+((2*Real.pi*y-X)/R)^2)=R^2*(R^2+d^2):=by
      unfold d
      rw[sq_abs]
      field_simp[hR0.ne'] <;>ring
    rw[he]
    nlinarith[mul_le_mul hRL (show R^2+d^2≤5*L^2 by linarith) (by positivity) (sq_nonneg L)]
  change q≤_
  rw[cubicFarWeight,Real.rpow_neg hR0.le]
  norm_num
  rw[←div_eq_mul_inv,←div_eq_mul_inv,div_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have H:=mul_le_mul_of_nonneg_right hR4 (show 0≤q by positivity)
  nlinarith only[H,hK0]

end
end R532
