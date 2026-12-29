module
public import R532.ShortInteriorDilationMax

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorMultiplier_scale {B:ℝ}(hB:0<B)(m:ℝ→ℝ)(g:GlideSchwartz)(x:ℝ):
    shortInteriorMultiplier (fun u=>m (B*u)) g x=
    shortInteriorMultiplier m (shortInteriorDilation B hB g) (x/B):=by
  unfold shortInteriorMultiplier
  let F:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*((m (B*|η|):ℂ)*(𝓕 g) η)
  have H:(fun η:ℝ=>Complex.exp ((2*Real.pi*η*(x/B):ℝ)*Complex.I)*((m |η|:ℂ)*(𝓕 (shortInteriorDilation B hB g)) η))=
      fun η=>((B⁻¹:ℝ):ℂ)*F (B⁻¹*η):=by
    funext η
    rw [shortInteriorDilation_fourier hB,show η/B=B⁻¹*η by ring]
    unfold F
    rw [abs_mul,abs_of_pos (inv_pos.mpr hB),show B*(B⁻¹*|η|)=|η| by rw [←mul_assoc,mul_inv_cancel₀ hB.ne',one_mul]]
    have hE: 2*Real.pi*η*(x/B)=2*Real.pi*(B⁻¹*η)*x:=by ring
    rw [hE];ring
  rw [H,integral_const_mul,Measure.integral_comp_inv_mul_left,abs_of_pos hB,Complex.real_smul]
  change (∫ η,F η)=_
  rw [←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ hB.ne',Complex.ofReal_one,one_mul]

theorem shortInteriorMultiplier_scale_bound {B p:ℝ}(hB:0<B)(hp:1<p)(m:ℝ→ℝ)(d:ℝ)
    (hm:ContDiffOn ℝ 2 m (Ioi 0))
    (hI:IntegrableOn (shortInteriorTriangleDensity m) (Ioi 0))
    (hInf:Tendsto m atTop (𝓝 d))(hdInf:Tendsto (fun u=>u*deriv m u) atTop (𝓝 0))
    (g:GlideSchwartz)
    (hMeas:Measurable (shortInteriorMultiplier m (shortInteriorDilation B hB g))):
    shortInteriorLpNorm p (shortInteriorMultiplier (fun u=>m (B*u)) g)≤
      ENNReal.ofReal (|d|+4*shortInteriorKernelMass*(∫u in Ioi 0,|shortInteriorTriangleDensity m u|))*shortInteriorLpNorm p g:=by
  let C:=|d|+4*shortInteriorKernelMass*(∫u in Ioi 0,|shortInteriorTriangleDensity m u|)
  have hF:shortInteriorMultiplier (fun u=>m (B*u)) g = fun x=>shortInteriorMultiplier m (shortInteriorDilation B hB g) (B⁻¹*x):=by
    funext x;rw [shortInteriorMultiplier_scale hB,show x/B=B⁻¹*x by ring]
  rw [hF,shortInteriorLpNorm_dilate (inv_pos.mpr hB) (by linarith:0<p) hMeas]
  have H:=shortInteriorMultiplier_bound m d hm hI hInf hdInf hp (shortInteriorDilation B hB g)
  rw [shortInteriorLpNorm_dilation hB (by linarith:0<p)] at H
  refine (mul_le_mul_right H _).trans_eq ?_
  change ENNReal.ofReal (B⁻¹^(-1/p))*(ENNReal.ofReal C*(ENNReal.ofReal (B^(-1/p))*shortInteriorLpNorm p g))=_
  rw [Real.inv_rpow hB.le]
  have hpos:0<B^(-1/p):=Real.rpow_pos_of_pos hB _
  calc
    _=ENNReal.ofReal C *(ENNReal.ofReal ((B^(-1/p))⁻¹)*ENNReal.ofReal (B^(-1/p)))*shortInteriorLpNorm p g:=by ac_rfl
    _=_:=by rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),inv_mul_cancel₀ hpos.ne',ENNReal.ofReal_one,mul_one]


end
end R532
