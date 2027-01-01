module
public import Gap.Recovery.Section10.ActualCommonM21AngleFields
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
set_option maxHeartbeats 1800000 in
theorem actual_common_M21_annulus_fraction (hn:0<n)(pair:SmoothPair ρ A)
    {W:Amb n→ℝ}(hW:Measurable W){g:ℝ→Amb n→ℝ}(hg:Measurable (Function.uncurry g))
    {t b M:ℝ}(ht:0<t)(hb:0<b)(hM:0≤M)
    (hWB:∀x,‖x‖=Real.sqrt n→W x∈Icc 0 M)(hgB:∀x,‖x‖=Real.sqrt n→g t x∈Icc 0 M):
    ENNReal.ofReal (∫l in b*t/2..b*t,RoundNormal.angularIHat n hn ρ A l (W∘radial n) (g t∘radial n))=
      ENNReal.ofReal t*(∫⁻β in Ioc (b/2) b, ENNReal.ofReal (commonM21AngleKernel (A:=A) (ρ:=ρ) W g β t)):=by
  let l:=b*t
  let U:=Ioc (b/2) b
  let ν:=volume.restrict U
  have hl:0<l:=mul_pos hb ht
  have hle:l/2≤l:=by linarith
  have hle':b/2≤b:=by linarith
  let a u:=RoundNormal.angularIHat n hn ρ A u (W∘radial n) (g t∘radial n)
  let f β:=commonM21AngleKernel (A:=A) (ρ:=ρ) W g β t
  have hgm:Measurable (g t):=Measurable.of_uncurry_left hg
  have hI:=actual_mixed_angle_time_integrable hn pair hW hgm hl hM hWB hgB
  have hScale:(∫u in l/2..l,a u)=t*(∫β in b/2..b,a (β*t)):=by
    have he:=intervalIntegral.smul_integral_comp_mul_right (f:=a) (a:=b/2) (b:=b) t
    rw [smul_eq_mul,show b/2*t=l/2 by unfold l;ring] at he
    exact he.symm
  have heq:∀ β∈U,a (β*t)=f β:=by
    intro β hβ
    exact (round_normal_trace_angle_kernel_eq_angularIHat_borel hn pair (mul_pos ((half_pos hb).trans hβ.1) ht) hW hgm
      (fun x hx=>(abs_of_nonneg (hWB x hx).1).le.trans (hWB x hx).2)
      (fun x hx=>(abs_of_nonneg (hgB x hx).1).le.trans (hgB x hx).2)).symm
  have hI':IntervalIntegrable (fun β=>a (β*t)) volume (b/2) b:=by
    have he:=hI.comp_mul_right (c:=t) (by simp) (by simp)
    rw [show (l/2)/t=b/2 by unfold l;field_simp,show l/t=b by unfold l;field_simp] at he
    exact he
  have hfI:Integrable f ν:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle'] at hI'
    exact hI'.congr ((ae_restrict_mem measurableSet_Ioc).mono heq)
  have hf₀:0≤ᵐ[ν] f:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    apply mul_nonneg (hWB x hx).1
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn (mul_pos ((half_pos hb).trans hβ.1) ht) hx hy).le (hgB y hy).1)
      (actual_phase_trace_angle_range hn pair hx hy).1
  change ENNReal.ofReal (∫u in l/2..l,a u)=ENNReal.ofReal t*(∫⁻β,ENNReal.ofReal (f β)∂ν)
  rw [hScale,intervalIntegral.integral_of_le hle',ENNReal.ofReal_mul ht.le,
    ←ofReal_integral_eq_lintegral_ofReal hfI hf₀]
  congr 2
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono heq)
end YauGap.Recovery
