module
public import R532.ActualAnnularFractionalLaw

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section

theorem physicalSmoothL2_ae_wide (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (hc:∀ξ∉Icc (-2:ℝ) 2,χ ξ=0):
    (physicalSmoothL2 f χ hχ D hD hχD:ℝ→ℂ)=ᵐ[volume]𝓕⁻ (physicalFrequencyCutoff f χ):=
by
  apply lineInv_toLp
  apply (integrableOn_iff_integrable_of_support_subset (s:=Icc (-2:ℝ) 2) ?_).mp
    (((physicalFrequencyCutoff_mem f χ hχ D hD hχD).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc)
  intro ξ h
  by_contra H
  exact h (by simp[physicalFrequencyCutoff,hc ξ H])

theorem physicalSmoothL2_power_wide (f:LineL2)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hc:HasCompactSupport χ)
    (D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(hBand:∀ξ∉Icc (-2:ℝ) 2,χ ξ=0)
    {p:ℝ}(hp:1<p):
    (∫⁻x,‖physicalSmoothL2 f χ hχ.continuous.measurable D hD hχD x‖ₑ^p)≤
      (physicalCutoffMass χ)^p*(∫⁻x,‖f x‖ₑ^p):=by
  let q:LinePacket:=hc.toSchwartzMap hχ
  have hK:Measurable (𝓕⁻ χ):=by
    change Measurable (𝓕⁻ (q:ℝ→ℂ))
    rw[SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ q).continuous.measurable
  have hM:=lineConvolution_young _ (f:ℝ→ℂ) hK (Lp.stronglyMeasurable f).measurable hp
  have he: (∫⁻x,‖physicalSmoothL2 f χ hχ.continuous.measurable D hD hχD x‖ₑ^p)=
      ∫⁻x,‖∫y,𝓕⁻ χ (x-y)*f y‖ₑ^p:=by
    apply lintegral_congr_ae
    filter_upwards[physicalSmoothL2_ae_wide f χ hχ.continuous.measurable D hD hχD hBand] with x hx
    rw[hx]
    exact congrArg (fun z:ℂ=>‖z‖ₑ^p) (lineSmooth_convolution χ hc hχ f x)
  rw[he]
  exact hM

theorem physical_dyadic_frequency_sum_wide (f:LineL2)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hc:HasCompactSupport χ)
    (D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(hBand:∀ξ∉Icc (-2:ℝ) 2,χ ξ=0)
    (j:ℕ){p:ℝ}(hp:2<p)(hp4:p<4):
    (∑k:Fin (2^j),∫⁻x,‖𝓕⁻ ((annularFreqCell j k).indicator (physicalFrequencyCutoff f χ)) x‖ₑ^p)≤
      (frequencySumConstant p*(physicalCutoffMass χ)^p)*(∫⁻x,‖f x‖ₑ^p):=by
  have H:=line_frequency_sum (n:=2^j) (fun k:Fin (2^j)=>(k.val:ℤ))
    (by intro a b hab;apply Fin.ext;change (a.val:ℤ)=(b.val:ℤ) at hab;exact_mod_cast hab) (-2+annularFreqWidth j/2)
    (annularFreqWidth_pos j) hp hp4 (physicalSmoothL2 f χ hχ.continuous.measurable D hD hχD)
  have he(k:Fin (2^j)):(-2+annularFreqWidth j/2)+annularFreqWidth j*(k.val:ℤ)=
      annularFreqLeft j k.val+annularFreqWidth j/2:=by
    unfold annularFreqLeft
    push_cast;ring
  simp_rw[he,physicalSharp_dyadic] at H
  exact H.trans (by rw[mul_assoc];gcongr;exact physicalSmoothL2_power_wide f χ hχ hc D hD hχD hBand (by linarith))

theorem cubicProjection_measurable_wide (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)
    (hχD:∀ξ,‖χ ξ‖≤D)(hBand:∀ξ∉Icc (-2:ℝ) 2,χ ξ=0)(j k:ℕ):
    Measurable (cubicProjection f χ j k):=by
  have hI:Integrable ((annularFreqCell j k).indicator (physicalFrequencyCutoff f χ)):=
    by
      have hI:Integrable (physicalFrequencyCutoff f χ):=by
        apply (integrableOn_iff_integrable_of_support_subset (s:=Icc (-2:ℝ) 2) ?_).mp
          (((physicalFrequencyCutoff_mem f χ hχ D hD hχD).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc)
        intro ξ h
        by_contra H
        exact h (by simp[physicalFrequencyCutoff,hBand ξ H])
      exact hI.indicator (annularFreqCell_measurable _ _)
  rw[cubicProjection,←Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hI)]
  exact (BoundedContinuousFunction.continuous _).measurable

theorem mixed_projection_mass_wide (f:LineL2)(p:ℝ)(hp:2≤p)(hp3:p≤3)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hc:HasCompactSupport χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (hBand:∀ξ∉Icc (-2:ℝ) 2,χ ξ=0)(j:ℕ):
    (∀k<2^j,Integrable (fun x=>‖cubicProjection f χ j k x‖^p))∧
    (∑k∈Finset.range (2^j),∫x,‖cubicProjection f χ j k x‖^p)≤mixedProjectionConstant p D χ*physicalPMass p f:=by
  by_cases hp2:p=2
  · subst p
    rw[mixedProjectionConstant,if_pos rfl]
    simp only[Real.rpow_two]
    exact ⟨fun k _=>(mixed_projection_two f χ hχ.continuous.measurable D hD hχD j k).1,mixed_projection_two_sum f χ hχ.continuous.measurable D hD hχD j⟩
  have hp':2<p:=lt_of_le_of_ne hp (Ne.symm hp2)
  have hp0:0<p:=by linarith
  have H:=physical_dyadic_frequency_sum_wide f χ hχ hc D hD hχD hBand j hp' (by linarith)
  have hI:Integrable (fun x=>‖f x‖^p):=by
    have HH:Integrable (fun x=>‖f x‖^((ENNReal.ofReal p).toReal)):=hf.integrable_norm_rpow (by simpa [ENNReal.ofReal_eq_zero] using hp0) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp0.le] using HH
  have hLin(g:ℝ→ℂ)(hg:Integrable (fun x=>‖g x‖^p)):
      (∫⁻x,‖g x‖ₑ^p)=ENNReal.ofReal (∫x,‖g x‖^p):=by
    rw[ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _=>Real.rpow_nonneg (norm_nonneg _) _)]
    apply lintegral_congr
    intro x
    rw[←ofReal_norm,←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  change _≤(frequencySumConstant p*(physicalCutoffMass χ)^p)*(∫⁻x,‖f x‖ₑ^p) at H
  rw[hLin f hI] at H
  let K:=frequencySumConstant p*(physicalCutoffMass χ)^p
  have hK:K≠⊤:=ENNReal.mul_ne_top (frequencySumConstant_ne_top hp0.le) (ENNReal.rpow_ne_top_of_nonneg hp0.le (physicalCutoffMass_ne_top χ hχ hc))
  have hfinite:K*ENNReal.ofReal (physicalPMass p f)≠⊤:=ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top
  have hEach:∀k:Fin (2^j),(∫⁻x,‖cubicProjection f χ j k x‖ₑ^p)<⊤:=by
    intro k
    exact (Finset.single_le_sum (fun k _=>bot_le) (Finset.mem_univ k)).trans_lt (H.trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have hF:∀k:Fin (2^j),Integrable (fun x=>‖cubicProjection f χ j k x‖^p):=by
    intro k
    have hm:=cubicProjection_measurable_wide f χ hχ.continuous.measurable D hD hχD hBand j k
    have hLp:MemLp (cubicProjection f χ j k) (ENNReal.ofReal p):=
      (memLp_iff_lintegral_rpow_eNorm_lt_top (by simpa [ENNReal.ofReal_eq_zero] using hp0) ENNReal.ofReal_ne_top hm.aestronglyMeasurable).mpr
        (by simpa[ENNReal.toReal_ofReal hp0.le] using hEach k)
    have HH:=hLp.integrable_norm_rpow (by simpa [ENNReal.ofReal_eq_zero] using hp0) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp0.le] using HH
  refine ⟨fun k hk=>hF ⟨k,hk⟩,?_⟩
  have hTo:=ENNReal.toReal_mono hfinite H
  change (∑k:Fin (2^j),∫⁻x,‖cubicProjection f χ j k x‖ₑ^p).toReal≤(K*ENNReal.ofReal (physicalPMass p f)).toReal at hTo
  rw[ENNReal.toReal_mul,ENNReal.toReal_ofReal (physicalPMass_nonneg p f),ENNReal.toReal_sum (fun k _=>(hEach k).ne)] at hTo
  simp_rw[hLin _ (hF _),ENNReal.toReal_ofReal (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _)] at hTo
  rw[←Fin.sum_univ_eq_sum_range (fun k:ℕ=>∫x,‖cubicProjection f χ j k x‖^p),mixedProjectionConstant,if_neg hp2]
  exact hTo


end
end R532
