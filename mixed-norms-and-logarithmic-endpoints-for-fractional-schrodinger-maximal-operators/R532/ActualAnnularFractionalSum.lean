module
public import R532.ActualAnnularFractionalCell
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff FourierTransform
noncomputable section
set_option maxHeartbeats 3000000

def FractionalAnnularSupport (χ:ℝ→ℂ):Prop:=∀ξ,¬(1/2≤|ξ|∧|ξ|≤2)→χ ξ=0

def fractionalAnnularEvolution (α:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(f:LineL2)(x:ℝ):ℂ:=
  actualPhaseEvolution (fractionalPhase α) (physicalFrequencyCutoff f χ) (fun _=>1) (x,T x)

def fractionalCellAmplitude (α:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(f:LineL2)(k:ℕ)(x:ℝ):ℝ:=
  physicalIntervalAmplitude (fractionalPhase α) (physicalFrequencyCutoff f χ) (x,T x) (annularFreqLeft 6 k) (annularFreqLeft 6 (k+1))

theorem fractionalAnnular_band (χ:ℝ→ℂ)(hSupp:FractionalAnnularSupport χ):
    ∀ξ∉Icc (-2:ℝ) 2,χ ξ=0:=by
  intro ξ hξ
  apply hSupp
  intro H
  exact hξ (abs_le.mp H.2)

theorem fractionalPhase_measurable (α:ℝ):Measurable (fractionalPhase α):=continuous_abs.measurable.pow_const _

theorem fractional_density_integrable (α:ℝ)(z:Plane)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (hSupp:FractionalAnnularSupport χ)(f:LineL2):
    Integrable (physicalPhaseDensity (fractionalPhase α) (physicalFrequencyCutoff f χ) z):=by
  have hI:Integrable (physicalFrequencyCutoff f χ):=by
    apply (integrableOn_iff_integrable_of_support_subset (s:=Icc (-2:ℝ) 2) ?_).mp
      (((physicalFrequencyCutoff_mem f χ hχ D hD hχD).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc)
    intro ξ h
    by_contra H
    exact h (by simp[physicalFrequencyCutoff,fractionalAnnular_band χ hSupp ξ H])
  apply (hI.norm.div_const (2*Real.pi)).mono'
  · exact ((physicalPhaseDensity_measurable _ _ (fractionalPhase_measurable α)
      (hχ.mul (Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable)).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ fun x=>(physicalPhaseDensity_norm _ _ _ _).le

theorem fractional_density_joint (α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(f:LineL2):
    Measurable (fun z:ℝ×ℝ=>physicalPhaseDensity (fractionalPhase α) (physicalFrequencyCutoff f χ) (z.1,T z.1) z.2):=
  (physicalPhaseDensity_measurable _ _ (fractionalPhase_measurable α)
    (hχ.mul (Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable)).comp ((measurable_fst.prodMk (hT.comp measurable_fst)).prodMk measurable_snd)

theorem fractionalAnnular_measurable (α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(f:LineL2):
    Measurable (fractionalAnnularEvolution α T χ f):=by
  unfold fractionalAnnularEvolution actualPhaseEvolution
  simp only[one_mul]
  exact (fractional_density_joint α T hT χ hχ f).stronglyMeasurable.integral_prod_right.measurable

theorem fractionalCell_measurable (α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(f:LineL2)(k:ℕ):
    Measurable (fractionalCellAmplitude α T χ f k):=by
  unfold fractionalCellAmplitude physicalIntervalAmplitude
  exact ((fractional_density_joint α T hT χ hχ f).stronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ico (annularFreqLeft 6 k) (annularFreqLeft 6 (k+1))))).measurable.norm

theorem fractionalCell_integrable {E:Set ℝ}(hVol:volume E≠⊤)(α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(f:LineL2)(k:ℕ):
    IntegrableOn (fractionalCellAmplitude α T χ f k) E:=by
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  apply (integrable_const (∫ξ in annularFreqCell 6 k,‖physicalFrequencyCutoff f χ ξ‖/(2*Real.pi))).mono'
    (fractionalCell_measurable α T hT χ hχ f k).aestronglyMeasurable
  exact ae_of_all _ fun x=>by
    rw[Real.norm_of_nonneg (show 0≤fractionalCellAmplitude α T χ f k x from norm_nonneg _)]
    unfold fractionalCellAmplitude physicalIntervalAmplitude
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun ξ=>physicalPhaseDensity_norm _ _ _ _))

theorem fractionalCell_inactive (α:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(hSupp:FractionalAnnularSupport χ)(f:LineL2)
    (k:ℕ)(hk:¬fractionalCellActive k)(x:ℝ):fractionalCellAmplitude α T χ f k x=0:=by
  have hK:24≤k∧k<40:=not_or.mp hk |> fun H=>⟨by omega,by omega⟩
  have hL:-(1/2:ℝ)≤annularFreqLeft 6 k:=by
    unfold annularFreqLeft annularFreqWidth
    norm_num
    have HK:24≤(k:ℝ):=by exact_mod_cast hK.1
    linarith
  have hR:annularFreqLeft 6 (k+1)≤1/2:=by
    unfold annularFreqLeft annularFreqWidth
    push_cast
    norm_num
    have HK:(k:ℝ)≤39:=by exact_mod_cast (show k≤39 by omega)
    linarith
  unfold fractionalCellAmplitude physicalIntervalAmplitude
  have HE:(fun ξ=>physicalPhaseDensity (fractionalPhase α) (physicalFrequencyCutoff f χ) (x,T x) ξ)=ᵐ[volume.restrict (Ico (annularFreqLeft 6 k) (annularFreqLeft 6 (k+1)))] fun _=>0:=by
    filter_upwards[ae_restrict_mem measurableSet_Ico,ae_mono Measure.restrict_le_self (Measure.ae_ne volume (-(1/2:ℝ)))] with ξ hξ hne
    have H:|ξ|<1/2:=abs_lt.mpr ⟨lt_of_le_of_ne (hL.trans hξ.1) (Ne.symm hne),hξ.2.trans_le hR⟩
    have hz:=hSupp ξ (fun h=>not_lt_of_ge h.1 H)
    simp[physicalPhaseDensity,physicalFrequencyCutoff,hz]
  rw[integral_congr_ae HE]
  simp

theorem fractionalAnnular_pointwise (α:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (hSupp:FractionalAnnularSupport χ)(f:LineL2)(x:ℝ):
    ‖fractionalAnnularEvolution α T χ f x‖≤∑k∈Finset.range 64,fractionalCellAmplitude α T χ f k x:=by
  let F:=physicalPhaseDensity (fractionalPhase α) (physicalFrequencyCutoff f χ) (x,T x)
  have hF:=fractional_density_integrable α (x,T x) χ hχ D hD hχD hSupp f
  have hEq:(∫ξ,F ξ)=annularFreqIntegral F 0 0:=by
    unfold annularFreqIntegral annularFreqCell annularFreqLeft annularFreqWidth
    norm_num
    rw[←integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards[Measure.ae_ne volume (2:ℝ)] with ξ hξ
    by_cases h:ξ∈Ico (-2:ℝ) 2
    · exact (indicator_of_mem h _).symm
    · have hBand:ξ∉Icc (-2:ℝ) 2:=fun H=>h ⟨H.1,lt_of_le_of_ne H.2 hξ⟩
      simp[h,F,physicalPhaseDensity,physicalFrequencyCutoff,fractionalAnnular_band χ hSupp ξ hBand]
  unfold fractionalAnnularEvolution actualPhaseEvolution
  simp only[one_mul]
  change ‖∫ξ,F ξ‖≤_
  rw[hEq,annularFreqIntegral_level6 F hF]
  exact norm_sum_le _ _
end
end R532
