module
public import R532.ShortInteriorTriangleBound

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorMultiplier (m:ℝ→ℝ)(g:GlideSchwartz)(x:ℝ):ℂ:=
  ∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*((m |η|:ℂ)*(𝓕 g) η)

def shortInteriorLpNorm (p:ℝ)(f:ℝ→ℂ):ℝ≥0∞:=
  (∫⁻x,‖f x‖ₑ^p)^(1/p)

theorem shortInteriorTriangleMix_measurable (m:ℝ→ℝ):Measurable (shortInteriorTriangleMix m):=by
  unfold shortInteriorTriangleMix
  have hm:Measurable (fun z:ℝ×ℝ=>(shortInteriorTriangleDensity m z.2:ℂ)*shortInteriorTriangle z.2 z.1):=
    ((Complex.continuous_ofReal.measurable.comp (shortInteriorTriangleDensity_measurable m)).comp measurable_snd).mul (shortInteriorTriangle_measurable.comp measurable_swap)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ)))).measurable

theorem shortInteriorMix_norm_bound (m:ℝ→ℝ)
    (hI:IntegrableOn (shortInteriorTriangleDensity m) (Ioi 0))(η:ℝ):
    ‖shortInteriorTriangleMix m η‖≤∫u in Ioi 0,|shortInteriorTriangleDensity m u|:=by
  unfold shortInteriorTriangleMix
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hI.abs
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (shortInteriorTriangle_nonneg hu η).2 (abs_nonneg _)).trans_eq (mul_one _)

theorem shortInteriorMultiplier_split (m:ℝ→ℝ)(d:ℝ)
    (hm:ContDiffOn ℝ 2 m (Ioi 0))
    (hI:IntegrableOn (shortInteriorTriangleDensity m) (Ioi 0))
    (hInf:Tendsto m atTop (𝓝 d))(hdInf:Tendsto (fun u=>u*deriv m u) atTop (𝓝 0))
    (g:GlideSchwartz)(x:ℝ):
    shortInteriorMultiplier m g x=(d:ℂ)*g x+
      ∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(shortInteriorTriangleMix m η*(𝓕 g) η):=by
  let P:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)
  let F:=fun η:ℝ=>P η*(d:ℂ)*(𝓕 g) η
  let G:=fun η:ℝ=>P η*(shortInteriorTriangleMix m η*(𝓕 g) η)
  have hP:Continuous P:=by unfold P;fun_prop
  have hPn:∀η:ℝ,‖P η‖=1:=by intro η;unfold P;rw [Complex.norm_exp];simp [Complex.mul_re]
  have hF:Integrable F:=(𝓕 g).integrable.bdd_mul (c:=|d|) ((hP.mul continuous_const).aestronglyMeasurable)
    (ae_of_all _ fun η=>by rw [norm_mul,hPn,one_mul,Complex.norm_real,Real.norm_eq_abs])
  have hG:Integrable G:=by
    have H:Integrable (fun η:ℝ=>P η*shortInteriorTriangleMix m η*(𝓕 g) η):=
      (𝓕 g).integrable.bdd_mul (c:=∫u in Ioi 0,|shortInteriorTriangleDensity m u|)
        (hP.measurable.mul (shortInteriorTriangleMix_measurable m)).aestronglyMeasurable
        (ae_of_all _ fun η=>by rw [norm_mul,hPn,one_mul];exact shortInteriorMix_norm_bound m hI η)
    convert H using 1
    ext η
    unfold G
    ring
  have hE:shortInteriorMultiplier m g x=∫η,F η+G η:=by
    unfold shortInteriorMultiplier
    apply integral_congr_ae
    filter_upwards [shortInteriorTriangleMix_repr m d hm hI hInf hdInf] with η hη
    change (m |η|:ℂ)=(d:ℂ)+shortInteriorTriangleMix m η at hη
    rw [hη]
    unfold F G P
    ring
  rw [hE,integral_add hF hG]
  have hInv:(∫η,F η)=(d:ℂ)*g x:=by
    have hGinv:g=𝓕⁻ (𝓕 g):=(fourierInv_fourier_eq g).symm
    conv_rhs=>rw [hGinv,glideInverse_integral]
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun η=>by unfold F P;ring
  rw [hInv]

theorem shortInteriorMultiplier_bound (m:ℝ→ℝ)(d:ℝ)
    (hm:ContDiffOn ℝ 2 m (Ioi 0))
    (hI:IntegrableOn (shortInteriorTriangleDensity m) (Ioi 0))
    (hInf:Tendsto m atTop (𝓝 d))(hdInf:Tendsto (fun u=>u*deriv m u) atTop (𝓝 0))
    {p:ℝ}(hp:1<p)(g:GlideSchwartz):
    shortInteriorLpNorm p (shortInteriorMultiplier m g)≤
      ENNReal.ofReal (|d|+4*shortInteriorKernelMass*(∫u in Ioi 0,|shortInteriorTriangleDensity m u|))*shortInteriorLpNorm p g:=by
  let F:=fun x:ℝ=>ENNReal.ofReal |d| *‖g x‖ₑ
  let G:=shortInteriorConvolution (shortInteriorTriangleEnvelope m) (fun y=>‖g y‖ₑ)
  have hF:Measurable F:=measurable_const.mul g.continuous.measurable.enorm
  have hG:Measurable G:=shortInteriorConvolution_measurable (shortInteriorTriangleEnvelope_measurable m) g.continuous.measurable.enorm
  have hp0:0<p:=by linarith
  have hPoint:∀x:ℝ,‖shortInteriorMultiplier m g x‖ₑ≤F x+G x:=by
    intro x
    rw [shortInteriorMultiplier_split m d hm hI hInf hdInf g x]
    refine (eNorm_add_le _ _).trans ?_
    rw [eNorm_mul,←ofReal_norm,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add le_rfl (by rw [←ofReal_norm];exact shortInteriorTriangleMix_dominated m hI g x)
  have H:shortInteriorLpNorm p (shortInteriorMultiplier m g)≤
      (∫⁻x,F x^p)^(1/p)+(∫⁻x,G x^p)^(1/p):=
    (ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPoint x) hp0.le)) (by positivity)).trans
      (ENNReal.lintegral_Lp_add_le hF.aemeasurable hG.aemeasurable hp.le)
  have hE:(∫⁻x,F x^p)^(1/p)=ENNReal.ofReal |d| *shortInteriorLpNorm p g:=by
    unfold F shortInteriorLpNorm
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul _ (g.continuous.measurable.enorm.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/p),←ENNReal.rpow_mul,
      show p*(1/p)=1 by field_simp,ENNReal.rpow_one]
  have hB: (∫⁻x,G x^p)^(1/p)≤
      ENNReal.ofReal (4*shortInteriorKernelMass*(∫u in Ioi 0,|shortInteriorTriangleDensity m u|))*shortInteriorLpNorm p g:=by
    have H:=shortInteriorConvolution_young (shortInteriorTriangleEnvelope_measurable m) g.continuous.measurable.enorm
      (p:=p) (q:=p) (r:=1) hp0 hp (by norm_num) le_rfl hp.le (by norm_num;ring)
    have HH:=ENNReal.rpow_le_rpow H (by positivity:0≤1/p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/p),div_self hp0.ne',ENNReal.rpow_one,
      div_one,←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at HH
    exact HH.trans (by simp only [ENNReal.rpow_one,shortInteriorLpNorm];rw [mul_comm];exact mul_le_mul_left (shortInteriorTriangleEnvelope_mass m hI) _)
  refine H.trans ?_
  rw [hE]
  refine (add_le_add le_rfl hB).trans_eq ?_
  rw [←add_mul,←ENNReal.ofReal_add (abs_nonneg _) (by positivity [shortInteriorKernelMass_nonneg,integral_nonneg (μ:=volume.restrict (Ioi 0)) (fun u:ℝ=>abs_nonneg (shortInteriorTriangleDensity m u))])]

end
end R532
