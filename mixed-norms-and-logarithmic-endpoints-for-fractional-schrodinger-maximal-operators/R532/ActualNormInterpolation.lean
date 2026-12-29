module
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Complex.Norm

@[expose] public section
namespace R532
open MeasureTheory Set
open scoped Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- The actual intermediate finite Lp norm on an arbitrary measure,
proved by Hölder with the conjugate exponents determined by the
strict convex combination of reciprocal indices. -/
theorem actualNorm_interpolation
    {X:Type*}[MeasurableSpace X](μ:Measure X){f:X→ℂ}
    (hf:AEStronglyMeasurable f μ){p p₀ p₁ θ:ℝ}
    (hp:0<p)(hp₀:0<p₀)(hp₁:0<p₁)(hθ:0<θ)(hθ1:θ<1)
    (he:p⁻¹=θ/p₀+(1-θ)/p₁):
    eLpNorm' f p μ≤(eLpNorm' f p₀ μ)^θ*(eLpNorm' f p₁ μ)^(1-θ):=by
  let a:=p*θ
  let b:=p*(1-θ)
  let A:=p₀/a
  let B:=p₁/b
  have ha:0<a:=mul_pos hp hθ
  have hb:0<b:=mul_pos hp (sub_pos.mpr hθ1)
  have hab:a+b=p:=by dsimp[a,b];ring
  have hA:0<A:=div_pos hp₀ ha
  have hB:0<B:=div_pos hp₁ hb
  have hAi:A⁻¹=a/p₀:=by dsimp[A];rw[inv_div]
  have hBi:B⁻¹=b/p₁:=by dsimp[B];rw[inv_div]
  have hSum:A⁻¹+B⁻¹=1:=by
    rw[hAi,hBi]
    calc
      _=p*(θ/p₀+(1-θ)/p₁):=by dsimp[a,b];ring
      _=1:=by rw[←he,mul_inv_cancel₀ hp.ne']
  have hA1:1<A:=by
    apply (inv_lt_one₀ hA).mp
    linarith only [hSum,inv_pos.mpr hB]
  have hAB:A.HolderConjugate B:=Real.holderConjugate_iff.mpr ⟨hA1,hSum⟩
  let F(x:X):ℝ≥0∞:=‖f x‖ₑ^a
  let G(x:X):ℝ≥0∞:=‖f x‖ₑ^b
  have hF:AEMeasurable F μ:=hf.eNorm.pow_const _
  have hG:AEMeasurable G μ:=hf.eNorm.pow_const _
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ hAB hF hG
  have hFG:(fun x=>F x*G x)=(fun x=>‖f x‖ₑ^p):=by
    funext x
    rw [←ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le,hab]
  have hFA:(fun x=>F x^A)=(fun x=>‖f x‖ₑ^p₀):=by
    funext x
    change (‖f x‖ₑ^a)^A=_
    rw [←ENNReal.rpow_mul,show a*A=p₀ by dsimp[A];field_simp]
  have hGB:(fun x=>G x^B)=(fun x=>‖f x‖ₑ^p₁):=by
    funext x
    change (‖f x‖ₑ^b)^B=_
    rw [←ENNReal.rpow_mul,show b*B=p₁ by dsimp[B];field_simp]
  change (∫⁻ x,F x*G x∂μ)≤(∫⁻x,F x^A∂μ)^(1/A)*(∫⁻x,G x^B∂μ)^(1/B) at H
  rw[hFG,hFA,hGB] at H
  rw [eLpNorm'_eq_lintegral_eNorm,eLpNorm'_eq_lintegral_eNorm,eLpNorm'_eq_lintegral_eNorm]
  refine (ENNReal.rpow_le_rpow H (one_div_nonneg.mpr hp.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ←ENNReal.rpow_mul,←ENNReal.rpow_mul,←ENNReal.rpow_mul,←ENNReal.rpow_mul]
  congr 1
  · congr 1
    rw [one_div A,hAi]
    dsimp[a]
    field_simp
  · congr 1
    rw [one_div B,hBi]
    dsimp[b]
    field_simp

/-- Exact current Mathlib guarded norm equals the true finite
power integral on a measurable representative. -/
theorem actualNorm_finite {X:Type*}[MeasurableSpace X](μ:Measure X){f:X→ℂ}
    (hf:AEStronglyMeasurable f μ){p:ℝ}(hp:0<p):
    eLpNorm f (ENNReal.ofReal p) μ=eLpNorm' f p μ:=by
  rw[eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]

end
end R532
