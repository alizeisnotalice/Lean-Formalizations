module
public import R545.ActualSpatialPairFubini
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform ComplexConjugate
noncomputable section
set_option maxHeartbeats 8000000

def actualSpatialPairConst (d:ℕ):ℝ:=max 1 (4*(actualGaussianPairConstant d/gaussianFloor d))

theorem actual_spatialPair_L1 {d:ℕ}{L:ℝ}(hL:0<L)(s:ℝ)
    (f g:EVec d→ℂ)(hf:Measurable f)(hg:Measurable g)(hfi:Integrable f)(hgi:Integrable g):
    ‖actualSpatialPairBilinear (2/L^2) s f g‖≤
      (max ((L^2)⁻¹) |s|)^(-(d:ℝ)/2)*(∫ξ,‖f ξ‖)*(∫η,‖g η‖):=by
  let K:ℝ:=(max ((L^2)⁻¹) |s|)^(-(d:ℝ)/2)
  have hK:0≤K:=Real.rpow_nonneg (by positivity) _
  have hCont:Continuous (𝓕 (chirpGaussian (d:=d) (2/L^2) s)):=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ (chirpGaussian_integrable (by positivity))
  have hMeas:Measurable (fun p:EVec d×EVec d=>actualSpatialPairKernel (2/L^2) s p.1 p.2*f p.1*conj (g p.2)):=
    ((hCont.measurable.comp (measurable_snd.sub measurable_fst)).mul (hf.comp measurable_fst)).mul
      (Complex.continuous_conj.measurable.comp (hg.comp measurable_snd))
  have hBound(p:EVec d×EVec d):
      ‖actualSpatialPairKernel (2/L^2) s p.1 p.2*f p.1*conj (g p.2)‖≤K*‖f p.1‖*‖g p.2‖:=by
    rw[norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (actual_Schrodinger_spatial_kernel_bound hL s _ _) (norm_nonneg _)) (norm_nonneg _)
  have hBI:Integrable (fun p:EVec d×EVec d=>K*‖f p.1‖*‖g p.2‖) (volume.prod volume):=
    (hfi.norm.const_mul K).mul_prod hgi.norm
  have hI:Integrable (fun p:EVec d×EVec d=>actualSpatialPairKernel (2/L^2) s p.1 p.2*f p.1*conj (g p.2)) (volume.prod volume):=
    hBI.mono hMeas.aestronglyMeasurable
      (Eventually.of_forall fun p=>by rw[Real.norm_of_nonneg (by positivity)];exact hBound p)
  unfold actualSpatialPairBilinear
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hI.norm hBI hBound).trans_eq ?_)
  rw[integral_prod_mul (f:=fun x:EVec d=>K*‖f x‖) (g:=fun x:EVec d=>‖g x‖),integral_const_mul]

theorem actual_spatialPair_L2 {d:ℕ}{h:ℝ}(hh:0<h)(s:ℝ)
    (f g:EVec d→ℂ)(hf:Measurable f)(hg:Measurable g)(hfi:Integrable f)(hgi:Integrable g)
    (hf2:Integrable (fun x=>‖f x‖^2))(hg2:Integrable (fun x=>‖g x‖^2)):
    ‖actualSpatialPairBilinear h s f g‖≤actualSpatialPairConst d*
      (∫ξ,‖f ξ‖^2)^(1/2:ℝ)*(∫η,‖g η‖^2)^(1/2:ℝ):=by
  obtain ⟨hfF,hFB⟩:=actual_complex_fourier_globalL2 f hf hfi hf2
  obtain ⟨hgF,hGB⟩:=actual_complex_fourier_globalL2 g hg hgi hg2
  let A:=fun x:EVec d=>‖𝓕 f x‖
  let B:=fun x:EVec d=>‖𝓕 g x‖
  have hA:Measurable A:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hfi).norm.measurable
  have hB:Measurable B:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hgi).norm.measurable
  have hALp:MemLp A 2 volume:=by
    rw[←integrable_norm_rpow_iff hA.aestronglyMeasurable (by norm_num) (by simp)]
    simpa only[A,ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_of_nonneg (norm_nonneg _)] using hfF
  have hBLp:MemLp B 2 volume:=by
    rw[←integrable_norm_rpow_iff hB.aestronglyMeasurable (by norm_num) (by simp)]
    simpa only[B,ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_of_nonneg (norm_nonneg _)] using hgF
  have hP:Integrable (fun x=>A x*B x):=hALp.integrable_mul hBLp
  have hPneg:Integrable (fun x=>A (-x)*B (-x)):=
    (Measure.measurePreserving_neg (volume:Measure (EVec d))).integrable_comp_of_integrable hP
  have hG:Measurable (fun x=>chirpGaussian h s x*(𝓕 f (-x))*conj (𝓕 g (-x))):=by
    exact ((by unfold chirpGaussian;fun_prop :Measurable (chirpGaussian (d:=d) h s)).mul
      ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hfi).measurable.comp measurable_neg)).mul
      (Complex.continuous_conj.measurable.comp ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hgi).measurable.comp measurable_neg))
  have hNorm(x:EVec d):‖chirpGaussian h s x*(𝓕 f (-x))*conj (𝓕 g (-x))‖≤A (-x)*B (-x):=by
    rw[norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (chirpGaussian_norm hh.le _)) (norm_nonneg _)
  have hGI:Integrable (fun x=>chirpGaussian h s x*(𝓕 f (-x))*conj (𝓕 g (-x))):=
    hPneg.mono hG.aestronglyMeasurable
      (Eventually.of_forall fun x=>by rw[Real.norm_of_nonneg (by dsimp[A,B];positivity)];exact hNorm x)
  rw[actual_spatialPair_fourier_identity hh s f g hf hg hfi hgi]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hGI.norm hPneg hNorm).trans ?_)
  rw[integral_neg_eq_self (fun x=>A x*B x) volume]
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg (p:=2) (q:=2) (by norm_num[Real.holderConjugate_iff])
    (Eventually.of_forall fun x=>norm_nonneg _) (Eventually.of_forall fun x=>norm_nonneg _)
    (show MemLp A (ENNReal.ofReal 2) volume by simpa using hALp)
    (show MemLp B (ENNReal.ofReal 2) volume by simpa using hBLp)
  simp only[Real.rpow_two] at H
  refine H.trans ?_
  have hD:0≤actualSpatialPairConst d:=zero_le_one.trans (le_max_left _ _)
  have hA0:0≤∫ξ,‖𝓕 f ξ‖^2:=integral_nonneg fun _=>sq_nonneg _
  have hB0:0≤∫ξ,‖𝓕 g ξ‖^2:=integral_nonneg fun _=>sq_nonneg _
  have hF':(∫ξ,‖𝓕 f ξ‖^2)≤actualSpatialPairConst d*(∫ξ,‖f ξ‖^2):=
    hFB.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg fun _=>sq_nonneg _))
  have hG':(∫ξ,‖𝓕 g ξ‖^2)≤actualSpatialPairConst d*(∫ξ,‖g ξ‖^2):=
    hGB.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg fun _=>sq_nonneg _))
  refine (mul_le_mul (Real.rpow_le_rpow hA0 hF' (by norm_num)) (Real.rpow_le_rpow hB0 hG' (by norm_num))
    (by positivity) (by positivity)).trans_eq ?_
  rw[Real.mul_rpow hD (integral_nonneg fun _=>sq_nonneg _),Real.mul_rpow hD (integral_nonneg fun _=>sq_nonneg _)]
  rw[show actualSpatialPairConst d^(1/2:ℝ)*(∫ξ,‖f ξ‖^2)^(1/2:ℝ)*
      (actualSpatialPairConst d^(1/2:ℝ)*(∫ξ,‖g ξ‖^2)^(1/2:ℝ))=
    (actualSpatialPairConst d^(1/2:ℝ)*actualSpatialPairConst d^(1/2:ℝ))*
      (∫ξ,‖f ξ‖^2)^(1/2:ℝ)*(∫ξ,‖g ξ‖^2)^(1/2:ℝ) by ring,
    ←Real.rpow_add_of_nonneg hD (by norm_num) (by norm_num),show (1/2:ℝ)+(1/2:ℝ)=1 by norm_num,Real.rpow_one]

end
end R545.Actual
