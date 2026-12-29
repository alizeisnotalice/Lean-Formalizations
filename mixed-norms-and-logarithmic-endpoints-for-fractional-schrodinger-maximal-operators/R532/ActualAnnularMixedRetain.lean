module
public import R532.ActualAnnularMixedFar
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal FourierTransform
noncomputable section

theorem mixedRetain_memLp (f:LineL2)(p:ℝ)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))(X R:ℝ):
    MemLp (cubicGlobalRetain f X R:ℝ→ℂ) (ENNReal.ofReal p):=by
  have H:=hf.indicator (actualSpatialWindow_measurable X R).nullMeasurableSet
  exact H.congr_norm (Lp.aestronglyMeasurable _) ((cubicGlobalRetain_ae f X R).symm.fun_comp norm)

theorem mixedRetain_mass (f:LineL2)(p:ℝ)(hp:0<p)(X R:ℝ):
    physicalPMass p (cubicGlobalRetain f X R)=∫y in actualSpatialWindow X R,‖f y‖^p:=by
  unfold physicalPMass
  rw[←integral_indicator (actualSpatialWindow_measurable _ _)]
  apply integral_congr_ae
  filter_upwards[cubicGlobalRetain_ae f X R] with y hy
  rw[hy]
  by_cases h:y∈actualSpatialWindow X R <;> simp[h,Real.zero_rpow hp.ne']

theorem mixed_input_L2_bound (f:LineL2)(p:ℝ)(hp:2≤p)(hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))(X R:ℝ)(hR:0<R)
    (hSupp:∀ᵐy∂volume,y∈actualSpatialWindow X R∨f y=0):
    ‖f‖≤(2*R)^(1/2-1/p)*physicalPNorm p f:=by
  let W:=actualSpatialWindow X R
  let μ:=volume.restrict W
  have hp0:0<p:=by linarith
  have hσ:0≤1/2-1/p:=by have H:1/p≤1/2:=(div_le_iff₀ hp0).mpr (by nlinarith);linarith
  have hM:μ Set.univ=ENNReal.ofReal (R/Real.pi):=by
    dsimp[μ,W,actualSpatialWindow]
    rw[Measure.restrict_apply_univ,Real.volume_Icc]
    congr 1
    field_simp [Real.pi_ne_zero];ring
  have hMeas:MeasurableSet W:=actualSpatialWindow_measurable _ _
  have hF:=hf.mono_measure (show μ≤volume from Measure.restrict_le_self)
  have h2:MemLp (f:ℝ→ℂ) 2 μ:=(Lp.memLp f).mono_measure Measure.restrict_le_self
  have H:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p:=2) (q:=ENNReal.ofReal p) (by exact_mod_cast ENNReal.ofReal_le_ofReal hp) h2.aestronglyMeasurable
  have hpow {q:ℝ}(hq:0<q):(∫y,‖f y‖^q∂μ)=physicalPMass q f:=by
    unfold physicalPMass
    rw[←integral_indicator hMeas]
    apply integral_congr_ae
    filter_upwards[hSupp] with y hy
    rcases hy with hy|hy
    · exact indicator_of_mem hy _
    · by_cases h:y∈W <;> simp[h,hy,Real.zero_rpow hq.ne']
  rw[h2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp),hF.eLpNorm_eq_integral_rpow_norm
    (by simpa [ENNReal.ofReal_eq_zero] using hp0) (by simp)] at H
  norm_num only [ENNReal.toReal_ofNat] at H
  rw[ENNReal.toReal_ofReal hp0.le,hpow (by norm_num:0<(2:ℝ)),hpow hp0,hM] at H
  have hvol:0≤R/Real.pi:=div_nonneg hR.le Real.pi_pos.le
  have hMbound:R/Real.pi≤2*R:=by
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith[mul_le_mul_of_nonneg_right Real.two_le_pi hR.le]
  rw[ENNReal.ofReal_rpow_of_nonneg hvol hσ,←ENNReal.ofReal_mul (Real.rpow_nonneg (physicalPMass_nonneg p f) _)] at H
  have HR: (physicalPMass 2 f)^(1/2:ℝ)≤(physicalPMass p f)^(1/p)*(R/Real.pi)^(1/2-1/p):=
    (ENNReal.ofReal_le_ofReal_iff (by positivity[physicalPMass_nonneg p f])).mp (by simpa only [one_div] using H)
  have hE:physicalPMass 2 f=‖f‖^2:=by unfold physicalPMass; simp only[Real.rpow_two];exact (frequencyL2_norm_sq f).symm
  rw[hE,←Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)] at HR
  unfold physicalPNorm
  exact HR.trans (by rw[mul_comm];exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hvol hMbound hσ) (Real.rpow_nonneg (physicalPMass_nonneg _ _) _))
end
end R532
