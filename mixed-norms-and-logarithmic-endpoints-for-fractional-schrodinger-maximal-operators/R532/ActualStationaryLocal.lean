module
public import R532.ActualStationaryTaylor

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualStationaryIntegrand (f:ℝ→ℝ)(A:ℝ→ℝ→ℂ)(L x:ℝ):ℂ:=
  A L x*actualPhaseExp (fun y=>L^2*(f y-f 0)) x

theorem actualStationaryIntegrand_continuous {f:ℝ→ℝ}{A:ℝ→ℝ→ℂ}(hf:Continuous f)
    (hA:∀L,Continuous (A L))(L:ℝ):Continuous (actualStationaryIntegrand f A L):=by
  unfold actualStationaryIntegrand actualPhaseExp
  fun_prop

/-- Local rescaled stationary phase limit on every fixed bounded z-window.
The amplitude may vary with the large parameter, as in the manuscript's
actual weighted stationary asymptotics. -/
theorem actualStationary_local_limit {f:ℝ→ℝ}(hf:ContDiff ℝ 2 f)(h0:deriv f 0=0)
    (A:ℝ→ℝ→ℂ)(A0:ℂ)(hA:∀L,Continuous (A L))
    {d M:ℝ}(hd:0<d)(hM:∀L≥1,∀x∈Icc (-d) d,‖A L x‖≤M)
    (hLim:∀z:ℝ,Tendsto (fun L:ℝ=>A L (z/L)) atTop (𝓝 A0))
    {R:ℝ}(hR:0<R):
    Tendsto (fun L:ℝ=>∫z in -R..R,actualStationaryIntegrand f A L (z/L)) atTop
      (𝓝 (A0*(∫z in -R..R,actualPhaseExp (fun y=>iteratedDeriv 2 f 0/2*y^2) z))):=by
  have hLe: -R≤R:=by linarith
  let ν:=volume.restrict (Ioc (-R) R)
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  rw [←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hLe]
  simp_rw [intervalIntegral.integral_of_le hLe]
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
  · exact Eventually.of_forall (fun L=>(actualStationaryIntegrand_continuous hf.continuous hA L
      |>.comp (continuous_id.div_const L)).aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop (max 1 (R/d))] with L hL
    have hL0:0<L:=zero_lt_one.trans_le ((le_max_left _ _).trans hL)
    have hLD:R≤L*d:=by
      have hh: R/d≤L:=(le_max_right (1:ℝ) (R/d)).trans hL
      linarith only [(div_le_iff₀ hd).mp hh]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
    have hX:z/L∈Icc (-d) d:=⟨(le_div_iff₀ hL0).2 (by linarith [hz.1]),
      (div_le_iff₀ hL0).2 (by linarith [hz.2])⟩
    unfold actualStationaryIntegrand
    rw [norm_mul,actualPhaseExp_norm,mul_one]
    exact hM L ((le_max_left _ _).trans hL) (z/L) hX
  · exact integrable_const _
  · apply ae_of_all
    intro z
    have H:=actualStationary_taylor hf h0 z
    have hE:Tendsto (fun L:ℝ=>actualPhaseExp (fun y=>L^2*(f y-f 0)) (z/L)) atTop
        (𝓝 (actualPhaseExp (fun y=>iteratedDeriv 2 f 0/2*y^2) z)):=by
      unfold actualPhaseExp
      have hC:Continuous (fun w:ℝ=>Complex.exp ((w:ℂ)*Complex.I)):=by fun_prop
      exact hC.continuousAt.tendsto.comp H
    exact (hLim z).mul hE

theorem actualStationary_local_change {f:ℝ→ℝ}{A:ℝ→ℝ→ℂ}{L R:ℝ}(hL:0<L):
    (∫z in -R..R,actualStationaryIntegrand f A L (z/L))=
      (L:ℂ)*(∫x in -R/L..R/L,actualStationaryIntegrand f A L x):=by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_comp_mul_right _ (inv_ne_zero hL.ne'),inv_inv]
  simp [Algebra.smul_def]

/-- Rescaled quadratic phase coefficient from the genuine Fresnel limit. -/
theorem actualStationary_quadratic_limit {c:ℝ}(hc:0<c):
    Tendsto (fun R:ℝ=>∫z in -R..R,actualPhaseExp (fun x=> -c*x^2) z) atTop
      (𝓝 ((Real.sqrt c:ℂ)⁻¹*actualFresnelConstant)):=by
  have hs:0<Real.sqrt c:=Real.sqrt_pos.2 hc
  have hC:Tendsto (fun R:ℝ=>R*Real.sqrt c) atTop atTop:=
    tendsto_id.atTop_mul_const hs
  have hEq(R:ℝ): (∫z in -R..R,actualPhaseExp (fun x=> -c*x^2) z)=
      (Real.sqrt c:ℂ)⁻¹*(∫z in -(R*Real.sqrt c)..R*Real.sqrt c,actualFresnel z):=by
    have H:∀z:ℝ,actualPhaseExp (fun x=> -c*x^2) z=actualFresnel (z*Real.sqrt c):=by
      intro z
      unfold actualPhaseExp actualFresnel
      congr 1
      push_cast
      rw [mul_pow,show (Real.sqrt c:ℂ)^2=(c:ℂ) by exact_mod_cast Real.sq_sqrt hc.le]
      ring
    simp_rw [H]
    rw [intervalIntegral.integral_comp_mul_right _ hs.ne']
    simp [Algebra.smul_def]
  simp_rw [hEq]
  exact ((actualFresnel_symmetric_limit.comp hC).const_mul _)

end
end R532
