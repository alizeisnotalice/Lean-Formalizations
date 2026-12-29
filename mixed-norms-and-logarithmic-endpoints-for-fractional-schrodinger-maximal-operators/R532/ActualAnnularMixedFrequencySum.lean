module
public import R532.ActualAnnularMixedScale

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal FourierTransform BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 2000000

theorem mixed_projection_two (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(j k:ℕ):
    Integrable (fun y=>‖cubicProjection f χ j k y‖^2)∧
      (∫y,‖cubicProjection f χ j k y‖^2)=∫ξ in annularFreqCell j k,‖physicalFrequencyCutoff f χ ξ‖^2:=by
  let a:=annularFreqLeft j k
  let b:=annularFreqLeft j (k+1)
  let h:=mixedScaledFrequency f χ hχ D hD hχD a b 0 1 (by norm_num)
  let g:=mixedScaledInput f χ hχ D hD hχD a b 0 1 (by norm_num)
  have hInv:=scaledFreqVector_inverse_general (physicalFrequencyCutoff f χ)
    (hχ.mul (Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable) (physicalFrequencyCutoff_mem f χ hχ D hD hχD) a b 0 1 (by norm_num)
  have hEq:(fun y=>‖g y‖^2)=ᵐ[volume]fun y=>‖cubicProjection f χ j k y‖^2:=by
    filter_upwards[hInv] with y hy
    change g y=_ at hy
    rw[hy,norm_mul,linePhase_norm,one_mul,one_mul]
    rfl
  refine ⟨((Lp.memLp g).integrable_norm_pow (by norm_num:2≠0)).congr hEq,?_⟩
  rw[←integral_congr_ae hEq,←frequencyL2_norm_sq]
  have H:=Lp.norm_fourier_eq g
  change ‖(𝓕 (𝓕⁻ h):LineL2)‖=‖g‖ at H
  rw[fourier_fourierInv_eq] at H
  rw[←H]
  have HH:=scaledFreqVector_energy (physicalFrequencyCutoff f χ)
    (hχ.mul (Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable) (physicalFrequencyCutoff_mem f χ hχ D hD hχD) a b 0 1 (by norm_num)
  change ‖h‖^2=1⁻¹*(∫ξ in annularFreqCell j k,‖physicalFrequencyCutoff f χ ξ‖^2) at HH
  simpa using HH

theorem mixed_projection_two_sum (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(j:ℕ):
    (∑k∈Finset.range (2^j),∫y,‖cubicProjection f χ j k y‖^2)≤D^2*physicalPMass 2 f:=by
  let F:=fun ξ=>‖physicalFrequencyCutoff f χ ξ‖^2
  have hF:Integrable F:=(physicalFrequencyCutoff_mem f χ hχ D hD hχD).integrable_norm_pow (by norm_num)
  simp_rw[(mixed_projection_two f χ hχ D hD hχD j _).2]
  change ∑k∈Finset.range (2^j),∫ξ in annularFreqCell j k,F ξ≤_
  have hDsj:Pairwise (Disjoint on annularFreqCell j):=by
    intro i k hik
    rcases lt_or_gt_of_ne hik with h|h
    · exact annularFreqCell_disjoint j h
    · exact (annularFreqCell_disjoint j h).symm
  rw[←integral_biUnion_finset _ (fun k _=>annularFreqCell_measurable j k) (hDsj.set_pairwise _) (fun k _=>hF.integrableOn)]
  apply (setIntegral_le_integral hF (ae_of_all _ fun _=>sq_nonneg _)).trans
  have H:∫ξ,F ξ≤∫ξ,D^2*‖(𝓕 f:LineL2) ξ‖^2:=by
    apply integral_mono hF (((Lp.memLp (𝓕 f:LineL2)).integrable_norm_pow (by norm_num:2≠0)).const_mul _)
    intro ξ
    unfold F physicalFrequencyCutoff
    rw[norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hχD ξ) 2) (sq_nonneg _)
  refine H.trans_eq ?_
  rw[integral_const_mul,←frequencyL2_norm_sq,Lp.norm_fourier_eq]
  unfold physicalPMass
  rw[frequencyL2_norm_sq]
  simp[Real.rpow_two]

def mixedProjectionConstant (p D:ℝ)(χ:ℝ→ℂ):ℝ:=
  if p=2 then D^2 else (frequencySumConstant p*(physicalCutoffMass χ)^p).toReal

theorem mixed_projection_mass (f:LineL2)(p:ℝ)(hp:2≤p)(hp3:p<3)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hc:HasCompactSupport χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(j:ℕ):
    (∀k<2^j,Integrable (fun x=>‖cubicProjection f χ j k x‖^p))∧
    (∑k∈Finset.range (2^j),∫x,‖cubicProjection f χ j k x‖^p)≤mixedProjectionConstant p D χ*physicalPMass p f:=by
  by_cases hp2:p=2
  · subst p
    rw[mixedProjectionConstant,if_pos rfl]
    simp only[Real.rpow_two]
    exact ⟨fun k _=>(mixed_projection_two f χ hχ.continuous.measurable D hD hχD j k).1,mixed_projection_two_sum f χ hχ.continuous.measurable D hD hχD j⟩
  have hp':2<p:=lt_of_le_of_ne hp (Ne.symm hp2)
  have hp0:0<p:=by linarith
  have H:=physical_dyadic_frequency_sum f χ hχ hc D hD hχD hBand j hp' (by linarith)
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
    have hm:=cubicProjection_measurable f χ hχ.continuous.measurable D hD hχD hBand j k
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
