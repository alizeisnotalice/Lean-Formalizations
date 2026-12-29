module
public import R532.ShortInteriorTriangleMix

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorTriangleEnvelope_measurable (m:ℝ→ℝ):Measurable (shortInteriorTriangleEnvelope m):=by
  unfold shortInteriorTriangleEnvelope
  apply Measurable.lintegral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ))) (f:=fun z:ℝ×ℝ=>ENNReal.ofReal (|shortInteriorTriangleDensity m z.2| *(4*z.2*shortInteriorEnvelope (z.2*z.1))))
  apply ENNReal.measurable_ofReal.comp
  exact (continuous_abs.measurable.comp ((shortInteriorTriangleDensity_measurable m).comp measurable_snd)).mul
    ((measurable_const.mul measurable_snd).mul (shortInteriorEnvelope_measurable.comp (measurable_snd.mul measurable_fst)))

theorem shortInteriorTriangleEnvelope_mass (m:ℝ→ℝ)
    (hI:IntegrableOn (shortInteriorTriangleDensity m) (Ioi 0)):
    (∫⁻x,shortInteriorTriangleEnvelope m x)≤
      ENNReal.ofReal (4*shortInteriorKernelMass*(∫u in Ioi 0,|shortInteriorTriangleDensity m u|)):=by
  let ν:=volume.restrict (Ioi (0:ℝ))
  let H:=fun z:ℝ×ℝ=>ENNReal.ofReal (|shortInteriorTriangleDensity m z.2| *(4*z.2*shortInteriorEnvelope (z.2*z.1)))
  have hH:Measurable H:=ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp ((shortInteriorTriangleDensity_measurable m).comp measurable_snd)).mul
    ((measurable_const.mul measurable_snd).mul (shortInteriorEnvelope_measurable.comp (measurable_snd.mul measurable_fst))))
  change (∫⁻x,∫⁻u,H (x,u)∂ν)≤_
  rw [lintegral_lintegral_swap hH.aemeasurable]
  have hRow:∀ᵐ u∂ν,(∫⁻x,H (x,u))≤ENNReal.ofReal (4*shortInteriorKernelMass*|shortInteriorTriangleDensity m u|):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    have hu0:0<u:=hu
    have hm:∀x:ℝ,H (x,u)=ENNReal.ofReal (|shortInteriorTriangleDensity m u| *(4*u))*ENNReal.ofReal (shortInteriorEnvelope (u*x)):=by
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
  have hN:∀u:ℝ,ENNReal.ofReal (4*shortInteriorKernelMass*|shortInteriorTriangleDensity m u|)=
      ENNReal.ofReal (4*shortInteriorKernelMass)*ENNReal.ofReal |shortInteriorTriangleDensity m u|:=fun u=>ENNReal.ofReal_mul (by positivity [shortInteriorKernelMass_nonneg])
  simp_rw [hN]
  have hm:Measurable (fun u=>ENNReal.ofReal |shortInteriorTriangleDensity m u|):=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (shortInteriorTriangleDensity_measurable m))
  rw [lintegral_const_mul _ hm,←ofReal_integral_eq_lintegral_ofReal (hI.abs) (ae_of_all _ fun _=>abs_nonneg _),
    ←ENNReal.ofReal_mul (by positivity [shortInteriorKernelMass_nonneg])]

theorem shortInteriorTriangleMix_dominated (m:ℝ→ℝ)
    (hI:IntegrableOn (shortInteriorTriangleDensity m) (Ioi 0))
    (g:GlideSchwartz)(x:ℝ):
    ENNReal.ofReal ‖∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(shortInteriorTriangleMix m η*(𝓕 g) η)‖≤
      shortInteriorConvolution (shortInteriorTriangleEnvelope m) (fun y=>‖g y‖ₑ) x:=by
  rw [shortInteriorTriangleMix_fubini m hI g x,ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have H:∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))),
      ‖(shortInteriorTriangleDensity m u:ℂ)*(∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(shortInteriorTriangle u η*(𝓕 g) η))‖ₑ≤
        ∫⁻y,ENNReal.ofReal (|shortInteriorTriangleDensity m u| *(4*u*shortInteriorEnvelope (u*(x-y))))*‖g y‖ₑ:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    have hu0:0<u:=hu
    have hB:=shortInterior_convolution_domination (shortInteriorTriangle u) (shortInteriorTriangle_integrable hu0)
      (fun y=>ENNReal.ofReal (4*u*shortInteriorEnvelope (u*y))) g
      (fun y=>ENNReal.ofReal_le_ofReal (shortInteriorTriangle_kernel_bound hu0 y)) x
    rw [enorm_mul,←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,←ofReal_norm]
    refine (mul_le_mul_right hB _).trans_eq ?_
    unfold shortInteriorConvolution
    have hMeas:Measurable (fun y:ℝ=>ENNReal.ofReal (4*u*shortInteriorEnvelope (u*(x-y)))*‖g y‖ₑ):=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (shortInteriorEnvelope_measurable.comp (by fun_prop)))).mul g.continuous.measurable.enorm
    rw [←lintegral_const_mul _ hMeas]
    apply lintegral_congr
    intro y
    rw [←mul_assoc,←ENNReal.ofReal_mul (abs_nonneg _)]
  refine (lintegral_mono_ae H).trans_eq ?_
  have hF:Measurable (fun z:ℝ×ℝ=>ENNReal.ofReal (|shortInteriorTriangleDensity m z.1| *(4*z.1*shortInteriorEnvelope (z.1*(x-z.2))))*‖g z.2‖ₑ):=
    (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp ((shortInteriorTriangleDensity_measurable m).comp measurable_fst)).mul
      ((measurable_const.mul measurable_fst).mul (shortInteriorEnvelope_measurable.comp (measurable_fst.mul (measurable_const.sub measurable_snd)))))).mul
      (g.continuous.measurable.enorm.comp measurable_snd)
  rw [lintegral_lintegral_swap hF.aemeasurable]
  unfold shortInteriorConvolution shortInteriorTriangleEnvelope
  apply lintegral_congr
  intro y
  have hMeas:Measurable (fun u:ℝ=>ENNReal.ofReal (|shortInteriorTriangleDensity m u| *(4*u*shortInteriorEnvelope (u*(x-y))))):=
    ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp (shortInteriorTriangleDensity_measurable m)).mul
      ((measurable_const.mul measurable_id).mul (shortInteriorEnvelope_measurable.comp (by fun_prop))))
  rw [lintegral_mul_const _ hMeas]

end
end R532
