module
public import R532.ShortInteriorBesselHLS

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorBesselMoment (D:ℝ):ℝ:=∫u in Ioi 0,u^(-D)*shortInteriorEnvelope u

theorem shortInteriorBesselMoment_integrable {D:ℝ}(hD:0<D)(hD1:D<1):
    IntegrableOn (fun u:ℝ=>u^(-D)*shortInteriorEnvelope u) (Ioi 0):=by
  let f:=fun u:ℝ=>u^(-D)*shortInteriorEnvelope u
  have hm:Measurable f:=(measurable_id.pow_const _).mul shortInteriorEnvelope_measurable
  have hI:IntegrableOn f (Ioo (0:ℝ) 1):=by
    have H:IntegrableOn (fun u:ℝ=>u^(-D)) (Ioo 0 1):=(intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num:0<(1:ℝ))).2 (by linarith)
    refine H.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f u from mul_nonneg (Real.rpow_nonneg hu.1.le _) (shortInteriorEnvelope_nonneg u))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _) (shortInteriorEnvelope_le_one u)
  have hI':IntegrableOn f (Ici 1):=by
    apply shortInteriorEnvelope_integrable.integrableOn.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ici] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f u from mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hu) _) (shortInteriorEnvelope_nonneg u))]
    exact mul_le_of_le_one_left (shortInteriorEnvelope_nonneg u) (Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith))
  exact (hI.union hI').mono_set (fun u hu=>by rcases lt_or_ge u 1 with h|h;exact Or.inl ⟨hu,h⟩;exact Or.inr h)

theorem shortInteriorBesselMoment_nonneg (D:ℝ):0 ≤ shortInteriorBesselMoment D:=by
  unfold shortInteriorBesselMoment
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
  exact mul_nonneg (Real.rpow_nonneg hu.le _) (shortInteriorEnvelope_nonneg u)

theorem shortInteriorBesselMoment_scale {D a:ℝ}(hD:0<D)(hD1:D<1)(ha:0<a):
    (∫⁻u in Ioi 0,ENNReal.ofReal (u^(-D)*shortInteriorEnvelope (a*u)))=
      ENNReal.ofReal (a^(D-1)*shortInteriorBesselMoment D):=by
  let F:ℝ→ℝ≥0∞:= (Ioi 0).indicator (fun u=>ENNReal.ofReal (u^(-D)*shortInteriorEnvelope u))
  have hm:Measurable F:=(ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul shortInteriorEnvelope_measurable)).indicator measurableSet_Ioi
  have hEq: (Ioi 0).indicator (fun u:ℝ=>ENNReal.ofReal (u^(-D)*shortInteriorEnvelope (a*u)))=fun u=>ENNReal.ofReal (a^D)*F (a*u):=by
    funext u
    by_cases hu:0<u
    · have h':a*u∈Ioi (0:ℝ):=mul_pos ha hu
      rw [indicator_of_mem (show u∈Ioi (0:ℝ) from hu),show F (a*u)=ENNReal.ofReal ((a*u)^(-D)*shortInteriorEnvelope (a*u)) by exact indicator_of_mem h' _,←ENNReal.ofReal_mul (by positivity),Real.mul_rpow ha.le hu.le]
      congr 1
      rw [←mul_assoc,←mul_assoc,←Real.rpow_add ha,add_neg_cancel,Real.rpow_zero,one_mul]
    · have h':a*u∉Ioi (0:ℝ):=not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hu))
      rw [indicator_of_notMem hu,show F (a*u)=0 from indicator_of_notMem h' _,mul_zero]
  rw [←lintegral_indicator measurableSet_Ioi,hEq]
  have hMeas:Measurable (fun u=>F (a*u)):=hm.comp (by fun_prop)
  rw [lintegral_const_mul _ hMeas,shortInteriorLIntegral_scale ha hm]
  unfold F
  rw [lintegral_indicator measurableSet_Ioi,←ofReal_integral_eq_lintegral_ofReal (shortInteriorBesselMoment_integrable hD hD1) (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu;exact mul_nonneg (Real.rpow_nonneg hu.le _) (shortInteriorEnvelope_nonneg u))]
  change ENNReal.ofReal (a^D)*(ENNReal.ofReal a⁻¹*ENNReal.ofReal (shortInteriorBesselMoment D))=_
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),←Real.rpow_neg_one,←Real.rpow_add ha,←ENNReal.ofReal_mul (by positivity)]
  rfl

def shortInteriorBesselKernelConstant (D:ℝ):ℝ:=4*(D^2+3*D)*(2*Real.pi)^(-D)*shortInteriorBesselMoment D

theorem shortInteriorBesselKernel_bound {D z:ℝ}(hD:0<D)(hD1:D<1)(hz:z≠0):
    shortInteriorTriangleEnvelope (shortInteriorBessel D) z≤
    ENNReal.ofReal (shortInteriorBesselKernelConstant D)*shortInteriorFractionalKernel D z:=by
  have hC:0≤4*(D^2+3*D)*(2*Real.pi)^(-D):=by positivity
  let C:=4*(D^2+3*D)*(2*Real.pi)^(-D)
  have hP:∀ᵐ u∂(volume.restrict (Ioi (0:ℝ))),ENNReal.ofReal (|shortInteriorTriangleDensity (shortInteriorBessel D) u| * (4*u*shortInteriorEnvelope (u*z)))≤
    ENNReal.ofReal C*ENNReal.ofReal (u^(-D)*shortInteriorEnvelope (|z| * u)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    have hu0:0<u:=hu
    rw [←ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    have hB:=shortInteriorBessel_density_bound hD hu0
    have hE:shortInteriorEnvelope (u*z)=shortInteriorEnvelope (|z| * u):=by unfold shortInteriorEnvelope;rw [abs_mul,abs_of_pos hu0,abs_mul,abs_abs,abs_of_pos hu0,mul_comm u |z|]
    rw [hE]
    refine (mul_le_mul_of_nonneg_right hB (by positivity [shortInteriorEnvelope_nonneg (|z| * u)])).trans_eq ?_
    have HE:u^(-D-1)*u=u^(-D):=by rw [Real.rpow_sub hu0,Real.rpow_one,div_mul_cancel₀ _ hu0.ne']
    calc
      _=4*(D^2+3*D)*(2*Real.pi)^(-D)*(u^(-D-1)*u)*shortInteriorEnvelope (|z| * u):=by ring
      _=_:=by rw [HE];ring
  unfold shortInteriorTriangleEnvelope
  refine (lintegral_mono_ae hP).trans_eq ?_
  have hMeas:Measurable (fun u:ℝ=>ENNReal.ofReal (u^(-D)*shortInteriorEnvelope (|z| * u))):=
    ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul (shortInteriorEnvelope_measurable.comp (by fun_prop)))
  rw [lintegral_const_mul _ hMeas,shortInteriorBesselMoment_scale hD hD1 (abs_pos.mpr hz),←ENNReal.ofReal_mul hC]
  unfold shortInteriorBesselKernelConstant shortInteriorFractionalKernel
  rw [←ENNReal.ofReal_mul (by positivity [shortInteriorBesselMoment_nonneg D])]
  congr 1;ring

end
end R532
