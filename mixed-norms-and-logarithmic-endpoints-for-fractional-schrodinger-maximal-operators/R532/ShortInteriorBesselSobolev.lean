module
public import R532.ShortInteriorBesselKernel

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorBesselKernelConstant_nonneg {D:ℝ}(hD:0<D):0 ≤ shortInteriorBesselKernelConstant D:=by
  unfold shortInteriorBesselKernelConstant;positivity [shortInteriorBesselMoment_nonneg D]

theorem shortInteriorBessel_physical (D:ℝ)(f:GlideSchwartz):
    (shortWeightedInput (-D) 0 f:ℝ→ℂ)=shortInteriorMultiplier (shortInteriorBessel D) f:=by
  funext x
  let g:=shortWeightedInput (-D) 0 f
  change g x=_
  conv_lhs=>rw [show g=𝓕⁻ (𝓕 g) by rw [fourierInv_fourier_eq],glideInverse_integral]
  unfold shortInteriorMultiplier
  apply integral_congr_ae
  refine ae_of_all _ (fun η=>?_)
  dsimp only
  unfold g
  rw [shortInteriorWeighted_fourier,Real.rpow_zero,mul_one]
  have hE:actualJapanese (2*Real.pi*η)=actualJapanese (2*Real.pi*|η|):=by
    unfold actualJapanese
    congr 2
    simp only [mul_pow,sq_abs]
  rw [hE];rfl

theorem shortInteriorBessel_convolution_bound {D:ℝ}(hD:0<D)(hD1:D<1)(g:GlideSchwartz)(x:ℝ):
    ‖shortWeightedInput (-D) 0 g x‖ₑ≤ENNReal.ofReal (shortInteriorBesselKernelConstant D)*
      shortInteriorConvolution (shortInteriorFractionalKernel D) (fun y=>‖g y‖ₑ) x:=by
  have hI:=shortInteriorBessel_density_integrable hD
  have hL:=shortInteriorBessel_limits hD
  have H:=shortInteriorMultiplier_split (shortInteriorBessel D) 0 ((shortInteriorBessel_smooth D).of_le (by simp)).contDiffOn hI hL.1 hL.2 g x
  rw [Complex.ofReal_zero,zero_mul,zero_add] at H
  rw [shortInteriorBessel_physical,H,←ofReal_norm]
  refine (shortInteriorTriangleMix_dominated _ hI g x).trans ?_
  unfold shortInteriorConvolution
  have hM:Measurable (fun y:ℝ=>shortInteriorFractionalKernel D (x-y)*‖g y‖ₑ):=
    ((shortInteriorFractionalKernel_measurable _).comp (by fun_prop)).mul g.continuous.measurable.eNorm
  rw [←lintegral_const_mul _ hM]
  apply lintegral_mono_ae
  have hN:∀ᵐ y:ℝ∂volume,y≠x:=by
    rw [ae_iff];simp
  filter_upwards [hN] with y hy
  rw [←mul_assoc]
  exact mul_le_mul_left (shortInteriorBesselKernel_bound hD hD1 (sub_ne_zero.mpr hy.symm)) _

theorem shortInteriorSchwartz_moment_ne_top (g:GlideSchwartz){p:ℝ}(hp:0<p):
    (∫⁻y,ENNReal.ofReal (‖g y‖^p))≠⊤:=by
  have hMem:=g.memLp (ENNReal.ofReal p) (by simp [hp]) volume
  have hN:=hMem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top g.continuous.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le] at hN
  intro H
  have H':(∫⁻a,‖g a‖ₑ^p)=⊤:=by
    simp_rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le];exact H
  rw [H',ENNReal.top_rpow_of_pos (by positivity)] at hN
  exact (lt_irrefl _ hN)

theorem shortInteriorBessel_sobolev {p q:ℝ}(hp:1<p)(hpq:p≤q):
    ∃C>0,∀g:GlideSchwartz,shortInteriorLpNorm q (shortWeightedInput (-(1/p-1/q)) 0 g)≤ENNReal.ofReal C*shortInteriorLpNorm p g:=by
  rcases hpq.lt_or_eq with hpq|rfl
  · let D:=1/p-1/q
    have hq:0<q:=by linarith
    have hD:0<D:=sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) hpq)
    have hDp:D<1/p:=sub_lt_self _ (by positivity)
    have hD1:D<1:=hDp.trans (div_lt_one (by linarith:0<p) |>.2 hp)
    let K:=(shortInteriorNearConstant D+shortInteriorFarConstant D p)*(6*p*2^(p-1)/(p-1))^(1/q)
    have hK:0<K:=by unfold K;positivity [shortInteriorNearConstant_pos hD,shortInteriorFarConstant_pos hp hDp]
    let F:=shortInteriorBesselKernelConstant D
    have hF:0≤F:=shortInteriorBesselKernelConstant_nonneg hD
    refine ⟨(F+1)*K,by positivity,?_⟩
    intro g
    let G:=fun x:ℝ=>‖g x‖
    let B:=(SchwartzMap.seminorm ℂ 0 0) g
    have hB:0≤B:=apply_nonneg _ _
    have hG:Measurable G:=g.continuous.norm.measurable
    have hStrong:=shortInteriorHLS hp hpq G hG (fun x=>norm_nonneg _) g.integrable.norm hB (SchwartzMap.norm_le_seminorm ℂ g) (shortInteriorSchwartz_moment_ne_top g (by linarith))
    have hConv:Measurable (shortInteriorConvolution (shortInteriorFractionalKernel D) (fun y=>‖g y‖ₑ)):=shortInteriorConvolution_measurable (shortInteriorFractionalKernel_measurable D) g.continuous.measurable.eNorm
    have hH:shortInteriorLpNorm q (shortWeightedInput (-D) 0 g)≤
      ENNReal.ofReal F*(∫⁻x,(shortInteriorConvolution (shortInteriorFractionalKernel D) (fun y=>‖g y‖ₑ) x)^q)^(1/q):=by
      unfold shortInteriorLpNorm
      refine (ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (shortInteriorBessel_convolution_bound hD hD1 g x) hq.le)) (by positivity)).trans_eq ?_
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      rw [lintegral_const_mul _ (hConv.pow_const _),ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show q*(1/q)=1 by field_simp,ENNReal.rpow_one]
    change (∫⁻x,(shortInteriorConvolution (shortInteriorFractionalKernel D) (fun y=>ENNReal.ofReal ‖g y‖) x)^q)^(1/q)≤ENNReal.ofReal K*(∫⁻x,ENNReal.ofReal (‖g x‖^p))^(1/p) at hStrong
    have hS: (∫⁻x,(shortInteriorConvolution (shortInteriorFractionalKernel D) (fun y=>‖g y‖ₑ) x)^q)^(1/q)≤ENNReal.ofReal K*shortInteriorLpNorm p g:=by
      simpa only [shortInteriorLpNorm,←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (show 0≤p by linarith)] using hStrong
    refine hH.trans ((mul_le_mul_right hS _).trans ?_)
    rw [←mul_assoc,←ENNReal.ofReal_mul hF]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith)) _
  · refine ⟨1,by norm_num,?_⟩
    intro g
    have H:shortWeightedInput 0 0 g=g:=by
      unfold shortWeightedInput
      have he:glidePaperSymbol 0 0 0 0=fun _=>1:=by funext η;simp [glidePaperSymbol,actualLogWeight]
      rw [he];simp
    simp [H]

end
end R532
