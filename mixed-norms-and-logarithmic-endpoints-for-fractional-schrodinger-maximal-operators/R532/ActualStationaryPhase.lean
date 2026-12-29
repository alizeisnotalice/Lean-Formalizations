module
public import R532.ActualStationaryTail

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
theorem actual_stationary_phase {d k c M:ℝ}(hd:0<d)(hk:0<k)(hc:0<c)(hM:0≤M)
    {f:ℝ→ℝ}(hf:ContDiff ℝ 2 f)(h0:deriv f 0=0)
    (hC:iteratedDeriv 2 f 0/2= -c)
    (hK:∀x∈Icc (-d) d,deriv (deriv f) x≤ -k)
    (A:ℝ→ℝ→ℂ)(A0:ℂ)(hA:∀t,ContDiff ℝ 1 (A t))
    (hBound:∀L≥1,∀x∈Icc (-d) d,‖A L x‖≤M ∧ ‖deriv (A L) x‖≤M)
    (hLim:∀z:ℝ,Tendsto (fun L:ℝ=>A L (z/L)) atTop (𝓝 A0)):
    Tendsto (fun L:ℝ=>(L:ℂ)*(∫x in -d..d,actualStationaryIntegrand f A L x)) atTop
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
  have hLocal:=actualStationary_local_limit hf h0 A A0 (fun t=>(hA t).continuous) hd
    (fun L hL x hx=>(hBound L hL x hx).1) hLim hR0
  rw [hC,Metric.tendsto_atTop] at hLocal
  obtain ⟨S,hS⟩:=hLocal (e/3) (by positivity)
  refine ⟨max (max 1 S) (R/d),fun L hL=>?_⟩
  have hL1:1≤L:=(le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL0:0<L:=zero_lt_one.trans_le hL1
  have hLS:S≤L:=(le_max_right (1:ℝ) S).trans ((le_max_left _ _).trans hL)
  have hSize:R/L≤d:=by
    apply (div_le_iff₀ hL0).2
    have H:R/d≤L:=(le_max_right (max 1 S) (R/d)).trans hL
    simpa [mul_comm] using (div_le_iff₀ hd).mp H
  have hE:=actualStationary_outer_error hd hk hL0 hR0 hM hSize hf h0 hK A hA (hBound L hL1)
  have h2:=hS L hLS
  have h3:=hT R hR1
  change dist ((L:ℂ)*(∫x in -d..d,actualStationaryIntegrand f A L x)) a<e
  have h1:dist ((L:ℂ)*(∫x in -d..d,actualStationaryIntegrand f A L x))
      (∫z in -R..R,actualStationaryIntegrand f A L (z/L))<e/3:=by
    rw [dist_eq_norm];exact hE.trans_lt hR3
  have h2':dist (∫z in -R..R,actualStationaryIntegrand f A L (z/L)) (g R)<e/3:=h2
  have H:=dist_triangle ((L:ℂ)*(∫x in -d..d,actualStationaryIntegrand f A L x))
    (∫z in -R..R,actualStationaryIntegrand f A L (z/L)) a
  have H2:=dist_triangle (∫z in -R..R,actualStationaryIntegrand f A L (z/L)) (g R) a
  linarith

end
end R532
