module
public import Gap.Recovery.Section8.ActualM23GeneralSources
public import Gap.Recovery.ActualM22TargetExact
public import Gap.Core.Comparison.CommonWedge
public import Gap.Recovery.Section10.ActualCommonM21PointAngle
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer Metric
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T D M₀:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 2500000 in
theorem actual_M23_dynamic_angle_readout_at (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
    {W F₀ F:Amb n→ℝ}(hW:Charge W)(hF₀:Charge F₀)(hFe:F=ᵐ[weighted ρ]F₀)
    {profile:ℝ→Amb n→ℝ}(m:CommonMask Q c C T D profile){t r:ℝ}(ht:t∈Ioc 0 T)(hr:r∈Ioc 0 1)
    (hV:J.v t=ᵐ[weighted ρ]W*profile t):
    (∫⁻x,ENNReal.ofReal (F x*commonM21AnglePoint (A:=A) (ρ:=ρ) J.v r t x)∂weighted ρ)=
      ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (r*t) (F₀∘radial n) ((W*profile t)∘radial n)):=by
  let τ:=weighted ρ
  have hG:=hW.mul (m.mask _ ht).charge
  obtain ⟨K,hK⟩:=hF₀.bdd
  obtain ⟨L,hL⟩:=hG.bdd
  have hEq(x:Amb n):commonM21AnglePoint (A:=A) (ρ:=ρ) J.v r t x=
      ∫y,kernel n (r*t) x y*(W*profile t) y*roundNormalTraceAngle n A x y∂τ:=by
    unfold commonM21AnglePoint
    apply integral_congr_ae
    filter_upwards [hV] with y hy
    rw [hy]
  let f x:=F₀ x*(∫y,kernel n (r*t) x y*(W*profile t) y*roundNormalTraceAngle n A x y∂τ)
  have hA:Measurable (fun x=>commonM21AnglePoint (A:=A) (ρ:=ρ) (fun _=>W*profile t) r t x):=(commonM21AnglePoint_measurable pair (g:=fun _=>W*profile t) (hG.meas.comp measurable_snd)).comp ((measurable_const : Measurable (fun _ : Amb n => (r,t))).prodMk measurable_id)
  have hfM:Measurable f:=hF₀.meas.mul hA
  have hfI:Integrable f τ:=by
    let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
    have hC:=round_normal_trace_angle_kernel_eq_angularIHat_borel hn pair (mul_pos hr.1 ht.1) hF₀.meas hG.meas hK hL
    let S:=sphere (0:Amb n) (Real.sqrt n)
    have hS:IsCompact S:=isCompact_sphere _ _
    obtain ⟨R,hR⟩:=(hS.prod hS).exists_bound_of_continuousOn (kernel_smooth hn (mul_pos hr.1 ht.1)).continuous.continuousOn
    have hBB:∀ᵐx∂τ,‖f x‖≤K*(R*L):=by
      filter_upwards [pair.2.2.1.2.1] with x hx
      have hInt:‖(∫y,kernel n (r*t) x y*(W*profile t) y*roundNormalTraceAngle n A x y∂τ)‖≤R*L:=by
        have hBnd:∀ᵐy∂τ,‖kernel n (r*t) x y*(W*profile t) y*roundNormalTraceAngle n A x y‖≤R*L:=by
          filter_upwards [pair.2.2.1.2.1] with y hy
          have hK:=hR (x,y) ⟨mem_sphere_zero_iff_norm.mpr hx,mem_sphere_zero_iff_norm.mpr hy⟩
          have hAng:=actual_phase_trace_angle_range hn pair hx hy
          rw [norm_mul,norm_mul,Real.norm_of_nonneg hAng.1]
          exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hAng.2).trans
            (mul_le_mul hK (hL y hy) (norm_nonneg _) ((norm_nonneg _).trans hK))
        simpa only [Measure.real,IsProbabilityMeasure.measure_univ,ENNReal.toReal_one,mul_one] using norm_integral_le_of_norm_le_const hBnd
      unfold f
      rw [norm_mul]
      exact mul_le_mul (hK x hx) hInt (norm_nonneg _) ((abs_nonneg (F₀ x)).trans (hK x hx))
    exact Integrable.of_bound hfM.aestronglyMeasurable _ hBB
  have hf₀:0≤ᵐ[τ]f:=by
    filter_upwards [pair.2.2.1.2.1] with x hx
    apply mul_nonneg (hF₀.pos x hx)
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn (mul_pos hr.1 ht.1) hx hy).le (hG.pos y hy)) (actual_phase_trace_angle_range hn pair hx hy).1
  have hMain:(∫⁻x,ENNReal.ofReal (F x*commonM21AnglePoint (A:=A) (ρ:=ρ) J.v r t x)∂τ)=∫⁻x,ENNReal.ofReal (f x)∂τ:=by
    apply lintegral_congr_ae
    filter_upwards [hFe] with x hx
    rw [hx,hEq]
  rw [hMain,←ofReal_integral_eq_lintegral_ofReal hfI hf₀]
  congr 1
  exact round_normal_trace_angle_kernel_eq_angularIHat_borel hn pair (mul_pos hr.1 ht.1) hF₀.meas hG.meas hK hL
end YauGap.Recovery
