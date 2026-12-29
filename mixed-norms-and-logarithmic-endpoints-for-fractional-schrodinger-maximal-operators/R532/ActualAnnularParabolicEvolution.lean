module
public import R532.ActualAnnularParabolicInput

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal
noncomputable section

def angularEvolution (φ:ℝ→ℝ)(χ f:ℝ→ℂ)(z:Plane):ℂ:=
  actualPhaseEvolution φ (angularFourier f) χ z

/-- Exact parabolic relation for actual physical input and the
rescaled smooth frequency cutoff, with no implicit frequency cutoff
on the physical input. -/
theorem angularEvolution_parabolic (φ:ℝ→ℝ)(χ f:ℝ→ℂ)(ν S:ℝ)(hS:0<S)(z:Plane):
    angularEvolution (actualScaledPhase φ ν S) χ (parabolicInput f ν S) (projectionMap (deriv φ ν) S z)=
      Complex.exp (-(Complex.I*((z.1*ν+z.2*φ ν:ℝ):ℂ)))*
      angularEvolution φ (fun ξ=>χ (S*(ξ-ν))) f z:=by
  let q:=Complex.exp (-(Complex.I*((z.1*ν+z.2*φ ν:ℝ):ℂ)))
  let F:=fun ξ=>χ (S*(ξ-ν))*physicalPhaseDensity φ (angularFourier f) z ξ
  have hSc:(S:ℂ)≠0:=by exact_mod_cast hS.ne'
  have he:∀η,χ η*physicalPhaseDensity (actualScaledPhase φ ν S) (angularFourier (parabolicInput f ν S))
      (projectionMap (deriv φ ν) S z) η=(q/(S:ℂ))*F (ν+η/S):=by
    intro η
    have hPhase:((projectionMap (deriv φ ν) S z).1*η+(projectionMap (deriv φ ν) S z).2*actualScaledPhase φ ν S η)=
      (z.1*(ν+η/S)+z.2*φ (ν+η/S))-(z.1*ν+z.2*φ ν):=by
      unfold actualScaledPhase projectionMap
      dsimp
      field_simp [hS.ne'];ring
    have hp:S*(ν+η/S-ν)=η:=by field_simp [hS.ne'];ring
    unfold F physicalPhaseDensity
    rw[hPhase,angularFourier_parabolicInput f ν S η hS,hp]
    push_cast
    rw[mul_sub,Complex.exp_sub]
    unfold q
    rw[Complex.exp_neg]
    field_simp [hSc,Complex.exp_ne_zero]
    <;> ring_nf
    <;> push_cast
    <;> ring
  unfold angularEvolution actualPhaseEvolution
  simp_rw[he]
  rw[integral_const_mul,real_affine_frequency_integral F ν hS,Complex.real_smul]
  unfold F
  field_simp [hSc]
  dsimp[q]
  ring_nf

/-- Exact original phase extension and scaled graph point, with the
physical modulus unchanged. Only support of the smooth cutoff is used. -/
theorem angularEvolution_parabolic_graph {E:Set ℝ}(G:AnnularGraph E)
    (φ:ℝ→ℝ)(χ f:ℝ→ℂ)(ν S:ℝ)(hS:8≤S)(hν:|ν|≤2)
    (hComp:G.phaseCompatible φ)(hR:1≤G.R/S^2)(hχ:∀η∉Icc (-1:ℝ) 1,χ η=0)(u:ℝ):
    ‖angularEvolution (scaledPhaseReal φ ν S) χ (parabolicInput f ν S)
      ((G.parabolicScale φ ν S hS hν hComp hR).planeMap u)‖=
    ‖angularEvolution φ (fun ξ=>χ (S*(ξ-ν))) f (G.planeMap (S^2*u))‖:=by
  have hG:(G.parabolicScale φ ν S hS hν hComp hR).planeMap u=
      projectionMap (deriv φ ν) S (G.planeMap (S^2*u)):=by
    unfold AnnularGraph.planeMap AnnularGraph.parabolicScale projectionMap
    dsimp;congr 1 <;> ring
  rw[hG]
  have hExt:angularEvolution (scaledPhaseReal φ ν S) χ (parabolicInput f ν S)
      (projectionMap (deriv φ ν) S (G.planeMap (S^2*u)))=
      angularEvolution (actualScaledPhase φ ν S) χ (parabolicInput f ν S)
      (projectionMap (deriv φ ν) S (G.planeMap (S^2*u))):=by
    unfold angularEvolution actualPhaseEvolution
    apply integral_congr_ae
    exact ae_of_all _ fun η=>by
      by_cases hx:η∈Icc (-1:ℝ) 1
      · have H:|η|≤3:=(abs_le.mpr hx).trans (by norm_num)
        unfold physicalPhaseDensity
        dsimp only
        rw[scaledPhaseReal_value_eq φ hS hν H]
        rfl
      · simp[hχ η hx]
  rw[hExt,angularEvolution_parabolic φ χ f ν S (by linarith),norm_mul,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,AnnularGraph.planeMap]
end
end R532
