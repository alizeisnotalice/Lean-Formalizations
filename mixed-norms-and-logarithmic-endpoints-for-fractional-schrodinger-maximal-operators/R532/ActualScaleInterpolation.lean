module
public import R532.ActualNormInterpolation
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

@[expose] public section
namespace R532
open MeasureTheory Set
open scoped Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2200000

/-- Undo a positive real scaling of the exact finite Lp seminorm. -/
theorem actualNorm_unscale {X:Type*}[MeasurableSpace X](μ:Measure X)
    {f:X→ℂ}{p k A:ℝ}(hp:0<p)(hk:0<k)(hA:0≤A)
    (h:eLpNorm' (k•f) p μ≤ENNReal.ofReal A):
    eLpNorm' f p μ≤ENNReal.ofReal (k⁻¹*A):=by
  have he:f=k⁻¹•(k•f):=by rw [smul_smul,inv_mul_cancel₀ hk.ne',one_smul]
  calc
    _=eLpNorm' (k⁻¹•(k•f)) p μ:=congrArg (fun g:X→ℂ=>eLpNorm' g p μ) he
    _=ENNReal.ofReal k⁻¹*eLpNorm' (k•f) p μ:=by
      rw [eLpNorm'_const_smul k⁻¹ hp,←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hk.le)]
    _≤ENNReal.ofReal k⁻¹*ENNReal.ofReal A:=mul_le_mul_right h _
    _=_:=(ENNReal.ofReal_mul (inv_nonneg.mpr hk.le)).symm

/-- Actual mixed smoothness interpolation in the original time
distribution proof, with the dyadic weights cancelling exactly.
The input norms are the literal scaled adjoint norms; no
assumption about the desired intermediate exponent is made. -/
theorem actualNorm_scaled_interpolation
    {X:Type*}[MeasurableSpace X](μ:Measure X){f:X→ℂ}
    (hf:AEStronglyMeasurable f μ){p p₁ θ:ℝ}
    (hp:0<p)(hp₁:0<p₁)(hθ:0<θ)(hθ1:θ<1)
    (hpRel:p⁻¹=θ/2+(1-θ)/p₁)
    {N L s s₀ s₁ A B v₀ v₁ d:ℝ}
    (hN:0<N)(hL:0<L)(hA:0≤A)(hB:0≤B)(hd:0≤d)
    (hs:s=θ*s₀+(1-θ)*s₁)
    (hn₀:eLpNorm' ((N^(s-s₀))•f) 2 μ≤ENNReal.ofReal (A*L^v₀*d))
    (hn₁:eLpNorm' ((N^(s-s₁))•f) p₁ μ≤ENNReal.ofReal (B*L^v₁)):
    eLpNorm' f p μ≤ENNReal.ofReal (A^θ*B^(1-θ)*L^(θ*v₀+(1-θ)*v₁)*d^θ):=by
  have hN₀:0<N^(s-s₀):=Real.rpow_pos_of_pos hN _
  have hN₁:0<N^(s-s₁):=Real.rpow_pos_of_pos hN _
  have h₀:=actualNorm_unscale μ (by norm_num:0<(2:ℝ)) hN₀ (by positivity) hn₀
  have h₁:=actualNorm_unscale μ hp₁ hN₁ (by positivity) hn₁
  have hW₀:0≤(N^(s-s₀))⁻¹*(A*L^v₀*d):=by positivity
  have hW₁:0≤(N^(s-s₁))⁻¹*(B*L^v₁):=by positivity
  refine (actualNorm_interpolation μ hf hp (by norm_num) hp₁ hθ hθ1 hpRel).trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow h₀ hθ.le) (ENNReal.rpow_le_rpow h₁ (by linarith))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hW₀ hθ.le,ENNReal.ofReal_rpow_of_nonneg hW₁ (by linarith),
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hW₀ _)]
  congr 1
  have hN0:(N^(s-s₀))⁻¹=N^(s₀-s):=by rw [←Real.rpow_neg hN.le];ring_nf
  have hN1:(N^(s-s₁))⁻¹=N^(s₁-s):=by rw [←Real.rpow_neg hN.le];ring_nf
  rw [hN0,hN1]
  rw [Real.mul_rpow (Real.rpow_nonneg hN.le _) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hN.le _) (by positivity),
    Real.mul_rpow (by positivity : 0≤A*L^v₀) hd,
    Real.mul_rpow hA (Real.rpow_nonneg hL.le _),
    Real.mul_rpow hB (Real.rpow_nonneg hL.le _)]
  simp_rw [←Real.rpow_mul hN.le,←Real.rpow_mul hL.le]
  have hc:(s₀-s)*θ+(s₁-s)*(1-θ)=0:=by rw [hs];ring
  calc
    _=(N^((s₀-s)*θ)*N^((s₁-s)*(1-θ)))*
      (A^θ*B^(1-θ))*(L^(v₀*θ)*L^(v₁*(1-θ)))*d^θ:=by ring
    _=_:=by
      rw [←Real.rpow_add hN,hc,Real.rpow_zero,one_mul,←Real.rpow_add hL]
      ring_nf

end
end R532
