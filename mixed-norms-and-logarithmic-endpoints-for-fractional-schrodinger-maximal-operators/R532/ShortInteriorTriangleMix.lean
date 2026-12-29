module
public import R532.ShortInteriorTriangleRepresent
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorTriangleDensity (m:ℝ→ℝ)(u:ℝ):ℝ:=u*deriv (deriv m) u

def shortInteriorTriangleMix (m:ℝ→ℝ)(η:ℝ):ℂ:=
  ∫u in Ioi 0,(shortInteriorTriangleDensity m u:ℂ)*shortInteriorTriangle u η

def shortInteriorTriangleEnvelope (m:ℝ→ℝ)(x:ℝ):ℝ≥0∞:=
  ∫⁻u in Ioi 0,ENNReal.ofReal (|shortInteriorTriangleDensity m u| *(4*u*shortInteriorEnvelope (u*x)))

theorem shortInteriorTriangleDensity_measurable (m:ℝ→ℝ):Measurable (shortInteriorTriangleDensity m):=by unfold shortInteriorTriangleDensity;fun_prop

theorem shortInteriorTriangle_measurable:Measurable (fun z:ℝ×ℝ=>shortInteriorTriangle z.1 z.2):=by
  unfold shortInteriorTriangle
  exact Complex.continuous_ofReal.measurable.comp (measurable_const.max (measurable_const.sub ((continuous_abs.measurable.comp measurable_snd).div measurable_fst)))

theorem shortInteriorTriangleMix_repr (m:ℝ→ℝ)(d:ℝ)
    (hm:ContDiffOn ℝ 2 m (Ioi 0))
    (hI:IntegrableOn (shortInteriorTriangleDensity m) (Ioi 0))
    (hInf:Tendsto m atTop (𝓝 d))(hdInf:Tendsto (fun u=>u*deriv m u) atTop (𝓝 0)):
    (fun η:ℝ=>(m |η|:ℂ))=ᵐ[volume] fun η=>(d:ℂ)+shortInteriorTriangleMix m η:=by
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with η hη
  have H:=shortInterior_triangle_representation m d hm hI hInf hdInf hη
  unfold shortInteriorTriangleMix
  change (m |η|:ℂ)=_
  rw [H,Complex.ofReal_add]
  have HH:Complex.ofReal (∫u in Ioi (0:ℝ),u*deriv (deriv m) u*(shortInteriorTriangle u η).re)=∫u in Ioi (0:ℝ),((u*deriv (deriv m) u*(shortInteriorTriangle u η).re:ℝ):ℂ):=integral_ofReal.symm
  rw [HH]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun u=>by unfold shortInteriorTriangleDensity shortInteriorTriangle;simp

theorem shortInteriorTriangleMix_fubini (m:ℝ→ℝ)(hI:IntegrableOn (shortInteriorTriangleDensity m) (Ioi 0))
    (g:GlideSchwartz)(x:ℝ):
    (∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(shortInteriorTriangleMix m η*(𝓕 g) η))=
    ∫u in Ioi 0,(shortInteriorTriangleDensity m u:ℂ)*
      (∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(shortInteriorTriangle u η*(𝓕 g) η)):=by
  let ν:=volume.restrict (Ioi (0:ℝ))
  let D:=fun u:ℝ=>(shortInteriorTriangleDensity m u:ℂ)
  let P:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)
  let H:=fun z:ℝ×ℝ=>P z.1*(D z.2*shortInteriorTriangle z.2 z.1*(𝓕 g) z.1)
  have hD:Integrable D ν:=hI.ofReal
  have hM:Measurable H:=(by unfold P;fun_prop : Measurable (fun z:ℝ×ℝ=>P z.1)).mul
    (((Complex.continuous_ofReal.measurable.comp (shortInteriorTriangleDensity_measurable m)).comp measurable_snd).mul
      (shortInteriorTriangle_measurable.comp measurable_swap)|>.mul ((𝓕 g).continuous.measurable.comp measurable_fst))
  have hH:Integrable H ((volume:Measure ℝ).prod ν):=by
    have hG:Integrable (fun z:ℝ×ℝ=>(𝓕 g) z.1*D z.2) ((volume:Measure ℝ).prod ν):=(𝓕 g).integrable.mul_prod hD
    apply hG.mono hM.aestronglyMeasurable
    have hPass:∀ᵐ z:ℝ×ℝ ∂((volume:Measure ℝ).prod ν),z.2∈Ioi (0:ℝ):=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
    filter_upwards [hPass] with z hz
    have hT:‖shortInteriorTriangle z.2 z.1‖≤1:=(shortInteriorTriangle_nonneg hz _).2
    have hP:‖P z.1‖=1:=by unfold P;rw [Complex.norm_exp];simp [Complex.mul_re]
    unfold H
    rw [norm_mul,hP,one_mul,norm_mul,norm_mul,norm_mul]
    calc
      _≤‖D z.2‖*1*‖(𝓕 g) z.1‖:=by gcongr
      _=_:=by ring
  calc
    _=∫η,∫u,H (η,u)∂ν:=by
      apply integral_congr_ae
      exact ae_of_all _ fun η=>by
        change P η*((∫u,D u*shortInteriorTriangle u η∂ν)*(𝓕 g) η)=∫u,H (η,u)∂ν
        rw [←integral_mul_const,←integral_const_mul]
    _=∫u, (∫η,H (η,u)) ∂ν:=integral_integral_swap hH
    _=_:=by
      change (∫u,(∫η,H (η,u))∂ν)=_
      apply integral_congr_ae
      exact ae_of_all _ fun u=>by
        dsimp only
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun η=>by unfold H P D;ring

end
end R532
