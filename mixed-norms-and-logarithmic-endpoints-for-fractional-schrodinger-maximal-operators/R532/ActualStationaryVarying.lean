module
public import R532.ActualStationaryTail
public import R532.ActualKernelSmoothCutoff

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Genuine leading stationary phase with negative second derivative,
uniformly bounded varying amplitude and true local amplitude limit.
The integral is on a fixed local chart and the parameter is L².
The complex coefficient includes the actual negative Fresnel phase. -/
theorem actual_stationary_phase_varying {d k c M:ℝ}(hd:0<d)(hk:0<k)(hc:0<c)(hM:0≤M)
    (f:ℝ→ℝ→ℝ)(hf:∀L,ContDiff ℝ 2 (f L))(h0:∀L,deriv (f L) 0=0)
    (hTaylor:∀z:ℝ,Tendsto (fun L:ℝ=>L^2*(f L (z/L)-f L 0)) atTop (𝓝 (-c*z^2)))
    (hK:∀L≥1,∀x∈Icc (-d) d,deriv (deriv (f L)) x≤ -k)
    (A:ℝ→ℝ→ℂ)(A0:ℂ)(hA:∀t,ContDiff ℝ 1 (A t))
    (hBound:∀L≥1,∀x∈Icc (-d) d,‖A L x‖≤M ∧ ‖deriv (A L) x‖≤M)
    (hLim:∀z:ℝ,Tendsto (fun L:ℝ=>A L (z/L)) atTop (𝓝 A0)):
    Tendsto (fun L:ℝ=>(L:ℂ)*(∫x in -d..d,actualStationaryIntegrand (f L) A L x)) atTop
      (𝓝 (A0*((Real.sqrt c:ℂ)⁻¹*actualFresnelConstant))):=by
  let a:ℂ:=A0*((Real.sqrt c:ℂ)⁻¹*actualFresnelConstant)
  let g:ℝ→ℂ:=fun R=>A0*(∫z in -R..R,actualPhaseExp (fun y=> -c*y^2) z)
  have hG:Tendsto g atTop (𝓝 a):=(actualStationary_quadratic_limit hc).const_mul _
  rw [Metric.tendsto_atTop] at hG ⊢
  intro e he
  obtain ⟨T,hT⟩:=hG (e/3) (by positivity)
  let R:ℝ:=max (max 1 T) ((24*(M+2*d*M)+1)/(k*e))
  have hR0:0<R:=zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hR1:T≤R:=(le_max_right (1:ℝ) T).trans (le_max_left _ _)
  have hR2:24*(M+2*d*M)+1≤k*e*R:=by
    have H:((24*(M+2*d*M)+1)/(k*e))≤R:=le_max_right _ _
    nlinarith only [(div_le_iff₀ (mul_pos hk he)).mp H]
  have hR3:(8/(k*R))*(M+2*d*M)<e/3:=by
    have H:0<k*R:=mul_pos hk hR0
    apply (lt_div_iff₀ (show (0:ℝ)<3 by norm_num)).2
    have H':((8/(k*R))*(M+2*d*M)*3)=(24*(M+2*d*M))/(k*R):=by ring
    rw [H']
    apply (div_lt_iff₀ H).2
    nlinarith only [hR2]
  have hLocal:Tendsto (fun L:ℝ=>∫z in -R..R,actualStationaryIntegrand (f L) A L (z/L)) atTop
      (𝓝 (A0*(∫z in -R..R,actualPhaseExp (fun y=> -c*y^2) z))):=by
    have hLe: -R≤R:=by linarith
    let ν:=volume.restrict (Ioc (-R) R)
    haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
    rw [←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hLe]
    simp_rw [intervalIntegral.integral_of_le hLe]
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
    · exact Eventually.of_forall (fun L=>(actualStationaryIntegrand_continuous (hf L).continuous (fun t=>(hA t).continuous) L
        |>.comp (continuous_id.div_const L)).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (max 1 (R/d))] with L hL
      have hL0:0<L:=zero_lt_one.trans_le ((le_max_left _ _).trans hL)
      have hLD:R≤L*d:=by
        have hh:R/d≤L:=(le_max_right (1:ℝ) (R/d)).trans hL
        linarith only [(div_le_iff₀ hd).mp hh]
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
      have hX:z/L∈Icc (-d) d:=⟨(le_div_iff₀ hL0).2 (by linarith [hz.1]),
        (div_le_iff₀ hL0).2 (by linarith [hz.2])⟩
      unfold actualStationaryIntegrand
      rw [norm_mul,actualPhaseExp_norm,mul_one]
      exact (hBound L ((le_max_left _ _).trans hL) (z/L) hX).1
    · exact integrable_const _
    · apply ae_of_all
      intro z
      have hE:Tendsto (fun L:ℝ=>actualPhaseExp (fun y=>L^2*(f L y-f L 0)) (z/L)) atTop
          (𝓝 (actualPhaseExp (fun y=> -c*y^2) z)):=by
        unfold actualPhaseExp
        have hC:Continuous (fun w:ℝ=>Complex.exp ((w:ℂ)*Complex.I)):=by fun_prop
        exact hC.continuousAt.tendsto.comp (hTaylor z)
      exact (hLim z).mul hE
  rw [Metric.tendsto_atTop] at hLocal
  obtain ⟨S,hS⟩:=hLocal (e/3) (by positivity)
  refine ⟨max (max 1 S) (R/d),fun L hL=>?_⟩
  have hL1:1≤L:=(le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL0:0<L:=zero_lt_one.trans_le hL1
  have hLS:S≤L:=(le_max_right (1:ℝ) S).trans ((le_max_left _ _).trans hL)
  have hSize:R/L≤d:=by
    apply (div_le_iff₀ hL0).2
    have H:R/d≤L:=(le_max_right (max 1 S) (R/d)).trans hL
    simpa [mul_comm] using (div_le_iff₀ hd).mp H
  have hE:=actualStationary_outer_error hd hk hL0 hR0 hM hSize (hf L) (h0 L) (hK L hL1) A hA (hBound L hL1)
  have h2:=hS L hLS
  have h3:=hT R hR1
  change dist ((L:ℂ)*(∫x in -d..d,actualStationaryIntegrand (f L) A L x)) a<e
  have h1:dist ((L:ℂ)*(∫x in -d..d,actualStationaryIntegrand (f L) A L x))
      (∫z in -R..R,actualStationaryIntegrand (f L) A L (z/L))<e/3:=by
    rw [dist_eq_norm];exact hE.trans_lt hR3
  have h2':dist (∫z in -R..R,actualStationaryIntegrand (f L) A L (z/L)) (g R)<e/3:=h2
  have H:=dist_triangle ((L:ℂ)*(∫x in -d..d,actualStationaryIntegrand (f L) A L x))
    (∫z in -R..R,actualStationaryIntegrand (f L) A L (z/L)) a
  have H2:=dist_triangle (∫z in -R..R,actualStationaryIntegrand (f L) A L (z/L)) (g R) a
  linarith

end
end R532
