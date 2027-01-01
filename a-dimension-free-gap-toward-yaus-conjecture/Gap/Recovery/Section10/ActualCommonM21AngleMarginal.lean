module
public import Gap.Recovery.Section10.ActualCommonM21AnnulusFields
public import Gap.Recovery.Section10.ActualCommonM21AnnulusFraction
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
set_option maxHeartbeats 1400000 in
theorem actual_common_M21_angle_marginal {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    {W:Amb n→ℝ}(hW:Measurable W){g:ℝ→Amb n→ℝ}(hg:Measurable (Function.uncurry g))
    {b t M:ℝ}(hb:0<b)(ht:0<t)(hM:0≤M)(hWB:∀x,‖x‖=Real.sqrt n→W x∈Icc 0 M)
    (hgB:∀x,‖x‖=Real.sqrt n→g t x∈Icc 0 M):
    (∫⁻x,ENNReal.ofReal (W x*commonM21AnnulusAngle (A:=A) (ρ:=ρ) g b t x)∂weighted ρ)=
      ∫⁻β in Ioc (b/2) b,ENNReal.ofReal (commonM21AngleKernel (A:=A) (ρ:=ρ) W g β t):=by
  let τ:=weighted ρ
  let l:=b*t
  have hl:0<l:=mul_pos hb ht
  have hle:l/2≤l:=by linarith only [hl]
  let a(u:ℝ)(x:Amb n):=∫y,kernel n u x y*g t y*roundNormalTraceAngle n A x y∂τ
  let q x:=commonM21AnnulusAngle (A:=A) (ρ:=ρ) g b t x
  have hS(x:Amb n): t*q x=∫u in l/2..l,a u x:=by
    have h:=intervalIntegral.smul_integral_comp_mul_right (f:=fun u=>a u x) (a:=b/2) (b:=b) t
    rw [smul_eq_mul,show b/2*t=l/2 by unfold l;ring,intervalIntegral.integral_of_le (by linarith only [hb]:b/2≤b)] at h
    exact h
  obtain ⟨hI,hEq⟩:=actual_mixed_angle_time_kernel hn pair hW (Measurable.of_uncurry_left hg) hl hM hWB hgB
  have hJ:Integrable (fun x=>W x*q x) τ:=by
    refine (hI.const_mul t⁻¹).congr (ae_of_all _ fun x=>?_)
    change t⁻¹*(W x*(∫u in l/2..l,a u x))=W x*q x
    rw [←hS];field_simp
  have hQ:0≤ᵐ[τ] fun x=>W x*q x:=by
    filter_upwards [pair.2.2.1.2.1] with x hx
    apply mul_nonneg (hWB x hx).1
    unfold q commonM21AnnulusAngle
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
    unfold commonM21AnglePoint
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn (mul_pos ((half_pos hb).trans hβ.1) ht) hx hy).le (hgB y hy).1) (actual_phase_trace_angle_range hn pair hx hy).1
  have hJ':(∫x,W x*q x∂τ)=t⁻¹*(∫u in l/2..l,RoundNormal.angularIHat n hn ρ A u (W∘radial n) (g t∘radial n)):=by
    rw [←hEq,←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change W x*q x=t⁻¹*(W x*(∫u in l/2..l,a u x))
    rw [←hS];field_simp
  rw [←ofReal_integral_eq_lintegral_ofReal hJ hQ,hJ',ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
  rw [actual_common_M21_annulus_fraction hn pair hW hg ht hb hM hWB hgB,←mul_assoc,←ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),inv_mul_cancel₀ ht.ne',ENNReal.ofReal_one,one_mul]
end YauGap.Recovery
