module
public import R532.ActualAnnularMixedRetain
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal FourierTransform
noncomputable section

/-- True norm comparison for an Lp function of finite support, and
the actual lower-exponent membership. No artificial support radius. -/
theorem diagonal_support_holder (f:LineL2)(p r:ℝ)(hr:0<r)(hrp:r≤p)
    (hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p))(S:Set ℝ)(hS:MeasurableSet S)
    (M:ℝ)(hM:0≤M)(hVol:volume S≤ENNReal.ofReal M)
    (hSupp:∀ᵐy∂volume,y∈S∨f y=0):
    MemLp (f:ℝ→ℂ) (ENNReal.ofReal r) ∧ physicalPNorm r f≤M^(1/r-1/p)*physicalPNorm p f:=by
  let μ:=volume.restrict S
  have hp:0<p:=hr.trans_le hrp
  have hσ:0≤1/r-1/p:=by
    have H:1/p≤1/r:=(div_le_div_iff₀ hp hr).mpr (by linarith)
    linarith
  have hVolfin:volume S≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVol
  have : IsFiniteMeasure μ:=⟨by simpa [μ] using lt_top_iff_ne_top.mpr hVolfin⟩
  have hF:=hf.mono_measure (show μ≤volume from Measure.restrict_le_self)
  have hR:MemLp (f:ℝ→ℂ) (ENNReal.ofReal r) μ:=hF.mono_exponent (ENNReal.ofReal_le_ofReal hrp)
  have hrp0:MemLp ((S.indicator (f:ℝ→ℂ))) (ENNReal.ofReal r) volume:=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hR
  have hRnd:MemLp (f:ℝ→ℂ) (ENNReal.ofReal r) volume:=hrp0.congr_norm (Lp.aestronglyMeasurable f)
    (by filter_upwards[hSupp] with y hy;rcases hy with hy|hy <;> simp[hy])
  refine ⟨hRnd,?_⟩
  have H:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p:=ENNReal.ofReal r) (q:=ENNReal.ofReal p) (ENNReal.ofReal_le_ofReal hrp) hR.aestronglyMeasurable
  have hpow {q:ℝ}(hq:0<q):(∫y,‖f y‖^q∂μ)=physicalPMass q f:=by
    unfold physicalPMass
    rw[←integral_indicator hS]
    apply integral_congr_ae
    filter_upwards[hSupp] with y hy
    rcases hy with hy|hy
    · exact indicator_of_mem hy _
    · by_cases h:y∈S <;> simp[h,hy,Real.zero_rpow hq.ne']
  rw[hR.eLpNorm_eq_integral_rpow_norm (by simpa[ENNReal.ofReal_eq_zero] using hr) ENNReal.ofReal_ne_top,
    hF.eLpNorm_eq_integral_rpow_norm (by simpa[ENNReal.ofReal_eq_zero] using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal hp.le,hpow hr,hpow hp] at H
  have hm:μ univ≤ENNReal.ofReal M:=by simpa[μ] using hVol
  have HH:= H.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hm hσ))
  rw[ENNReal.ofReal_rpow_of_nonneg hM hσ,←ENNReal.ofReal_mul (Real.rpow_nonneg (physicalPMass_nonneg _ _) _)] at HH
  have HR: (physicalPMass r f)^(1/r)≤(physicalPMass p f)^(1/p)*M^(1/r-1/p):=
    (ENNReal.ofReal_le_ofReal_iff (by positivity[physicalPMass_nonneg p f])).mp (by simpa only [one_div] using HH)
  unfold physicalPNorm
  simpa only [mul_comm] using HR
end
end R532
