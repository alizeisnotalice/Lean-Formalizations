module
public import Gap.Recovery.Section10.ActualPhaseP29Heat
public import Gap.Recovery.Section10.ActualPhaseP27UniformRow

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

/-- Uniform interval average from all genuine short-time samples.
This does not require selecting a maximizing time or assuming a
measurable choice of maximizer. -/
theorem phase_annulus_average_bound {l s:ℝ}(hl:0<l)(hs:0<s)
    (F:ℝ→ℝ)(D:ℝ≥0∞)(hF:∀x∈Ioc (l/2) l,0≤F x)
    (hD:∀ x∈Ioc (l/2) l,ENNReal.ofReal (s⁻¹*F x)≤D):
    ENNReal.ofReal (2*(∫x in l/2..l,F x)/l)≤ENNReal.ofReal s*D:=by
  by_cases htop:D=⊤
  · rw [htop,ENNReal.mul_top ((ENNReal.ofReal_pos.mpr hs).ne')]
    exact le_top
  let μ:=volume.restrict (Ioc (l/2) l)
  let _ : IsFiniteMeasure μ:=Real.isFiniteMeasure_restrict_Ioc _ _
  have hF₀:0≤ᵐ[μ] F:=(ae_restrict_mem measurableSet_Ioc).mono fun x hx=>hF x hx
  have hFD:∀ᵐx∂μ,F x≤s*D.toReal:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    have h:=hD x hx
    rw [←ENNReal.ofReal_toReal htop] at h
    have h':s⁻¹*F x≤D.toReal:=(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h
    have he:=mul_le_mul_of_nonneg_left h' hs.le
    rwa [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul] at he
  have hInt: (∫x,F x∂μ)≤∫_,s*D.toReal∂μ:=
    integral_mono_of_nonneg hF₀ (integrable_const _) hFD
  rw [intervalIntegral.integral_of_le (by linarith only [hl])]
  have hvol: μ.real univ=l/2:=by
    unfold μ Measure.real
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith only [hl])]
    ring
  rw [integral_const,smul_eq_mul,hvol] at hInt
  rw [←ENNReal.ofReal_toReal htop,←ENNReal.ofReal_mul hs.le]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hl).mpr
  nlinarith only [hInt]

end YauGap.Recovery
