module
public import R532.ShortInteriorLowAmplitudeBudget

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorDensityEnvelope (h:ℝ→ℝ)(x:ℝ):ℝ≥0∞:=
  ∫⁻u in Ioi 0,ENNReal.ofReal (|h u| *(4*u*shortInteriorEnvelope (u*x)))

theorem shortInteriorDensityEnvelope_measurable (h:ℝ→ℝ)(hh:Measurable h):Measurable (shortInteriorDensityEnvelope h):=by
  unfold shortInteriorDensityEnvelope
  apply Measurable.lintegral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ))) (f:=fun z:ℝ×ℝ=>ENNReal.ofReal (|h z.2| *(4*z.2*shortInteriorEnvelope (z.2*z.1))))
  apply ENNReal.measurable_ofReal.comp
  exact (continuous_abs.measurable.comp ((hh).comp measurable_snd)).mul
    ((measurable_const.mul measurable_snd).mul (shortInteriorEnvelope_measurable.comp (measurable_snd.mul measurable_fst)))

theorem shortInteriorDensityEnvelope_mass (h:ℝ→ℝ)(hh:Measurable h)
    (hI:IntegrableOn h (Ioi 0)):
    (∫⁻x,shortInteriorDensityEnvelope h x)≤
      ENNReal.ofReal (4*shortInteriorKernelMass*(∫u in Ioi 0,|h u|)):=by
  let ν:=volume.restrict (Ioi (0:ℝ))
  let H:=fun z:ℝ×ℝ=>ENNReal.ofReal (|h z.2| *(4*z.2*shortInteriorEnvelope (z.2*z.1)))
  have hH:Measurable H:=ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp ((hh).comp measurable_snd)).mul
    ((measurable_const.mul measurable_snd).mul (shortInteriorEnvelope_measurable.comp (measurable_snd.mul measurable_fst))))
  change (∫⁻x,∫⁻u,H (x,u)∂ν)≤_
  rw [lintegral_lintegral_swap hH.aemeasurable]
  have hRow:∀ᵐ u∂ν,(∫⁻x,H (x,u))≤ENNReal.ofReal (4*shortInteriorKernelMass* |h u|):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    have hu0:0<u:=hu
    have hm:∀x:ℝ,H (x,u)=ENNReal.ofReal (|h u| *(4*u))*ENNReal.ofReal (shortInteriorEnvelope (u*x)):=by
      intro x
      unfold H
      rw [←mul_assoc,ENNReal.ofReal_mul (by positivity)]
    simp_rw [hm]
    have hm':Measurable (fun x:ℝ=>ENNReal.ofReal (shortInteriorEnvelope (u*x))):=
      ENNReal.measurable_ofReal.comp (shortInteriorEnvelope_measurable.comp (by fun_prop))
    rw [lintegral_const_mul _ hm']
    have hB:=shortInteriorEnvelope_scaled_integral hu0 (r:=1) le_rfl
    simp only [ENNReal.rpow_one] at hB
    refine (mul_le_mul_right hB _).trans_eq ?_
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    <;> ring
  refine (lintegral_mono_ae hRow).trans_eq ?_
  have hN:∀u:ℝ,ENNReal.ofReal (4*shortInteriorKernelMass* |h u|)=
      ENNReal.ofReal (4*shortInteriorKernelMass)*ENNReal.ofReal |h u|:=fun u=>ENNReal.ofReal_mul (by positivity [shortInteriorKernelMass_nonneg])
  simp_rw [hN]
  have hm:Measurable (fun u=>ENNReal.ofReal |h u|):=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hh))
  rw [lintegral_const_mul _ hm,←ofReal_integral_eq_lintegral_ofReal (hI.abs) (ae_of_all _ fun _=>abs_nonneg _),
    ←ENNReal.ofReal_mul (by positivity [shortInteriorKernelMass_nonneg])]

theorem shortInteriorDensityEnvelope_mono {m h:ℝ→ℝ}
    (hB:∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))),|shortInteriorTriangleDensity m u|≤|h u|)(x:ℝ):
    shortInteriorTriangleEnvelope m x≤ shortInteriorDensityEnvelope h x:=by
  apply lintegral_mono_ae
  filter_upwards [hB,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu hu0
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu (by positivity [show 0<u from hu0,shortInteriorEnvelope_nonneg (u*x)]))

end
end R532
