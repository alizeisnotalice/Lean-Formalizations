module
public import R532.ActualFractionalStationary

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def glideStationaryIntegrand (f:ℝ→ℝ)(A:ℕ→ℝ→ℂ)(L:ℕ→ℝ)(i:ℕ)(x:ℝ):ℂ:=
  A i x*actualPhaseExp (fun y=>(L i)^2*(f y-f 0)) x

theorem glideStationary_local_limit {f:ℝ→ℝ}(hf:ContDiff ℝ 2 f)(h0:deriv f 0=0)
    (A:ℕ→ℝ→ℂ)(L:ℕ→ℝ)(hL:Tendsto L atTop atTop)(A0:ℂ)(hA:∀i,Continuous (A i))
    {d M:ℝ}(hd:0<d)(hM:∀ᶠ i:ℕ in atTop,∀x∈Icc (-d) d,‖A i x‖≤M)
    (hLim:∀z:ℝ,Tendsto (fun i=>A i (z/L i)) atTop (𝓝 A0))
    {R:ℝ}(hR:0<R):
    Tendsto (fun i:ℕ=>∫z in -R..R,glideStationaryIntegrand f A L i (z/L i)) atTop
      (𝓝 (A0*(∫z in -R..R,actualPhaseExp (fun y=>iteratedDeriv 2 f 0/2*y^2) z))):=by
  have hLe: -R≤R:=by linarith
  let ν:=volume.restrict (Ioc (-R) R)
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  rw [←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hLe]
  simp_rw [intervalIntegral.integral_of_le hLe]
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
  · exact Eventually.of_forall (fun i=>((actualStationaryIntegrand_continuous hf.continuous (A:=fun _=>A i) (fun _=>hA i) (L i)).comp (continuous_id.div_const (L i))).aestronglyMeasurable)
  · filter_upwards [hL.eventually_ge_atTop (max 1 (R/d)),hM] with i hi hMi
    have hL0:0<L i:=zero_lt_one.trans_le ((le_max_left _ _).trans hi)
    have hLD:R≤L i*d:=by
      have hh:R/d≤L i:=(le_max_right (1:ℝ) (R/d)).trans hi
      linarith only [(div_le_iff₀ hd).mp hh]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
    have hX:z/L i∈Icc (-d) d:=⟨(le_div_iff₀ hL0).2 (by linarith [hz.1]),
      (div_le_iff₀ hL0).2 (by linarith [hz.2])⟩
    unfold glideStationaryIntegrand
    rw [norm_mul,actualPhaseExp_norm,mul_one]
    exact hMi _ hX
  · exact integrable_const _
  · apply ae_of_all
    intro z
    have H:=(actualStationary_taylor hf h0 z).comp hL
    have hE:Tendsto (fun i=>actualPhaseExp (fun y=>(L i)^2*(f y-f 0)) (z/L i)) atTop
        (𝓝 (actualPhaseExp (fun y=>iteratedDeriv 2 f 0/2*y^2) z)):=by
      unfold actualPhaseExp
      have hC:Continuous (fun w:ℝ=>Complex.exp ((w:ℂ)*Complex.I)):=by fun_prop
      exact hC.continuousAt.tendsto.comp H
    exact (hLim z).mul hE

/-- Actual stationary limit for an arbitrary sequence of scales and
amplitudes. This removes the artificial requirement that the amplitude
be indexed injectively by the stationary large parameter. -/
theorem glideStationary_sequence {d k c M:ℝ}(hd:0<d)(hk:0<k)(hc:0<c)(hM:0≤M)
    {f:ℝ→ℝ}(hf:ContDiff ℝ 2 f)(h0:deriv f 0=0)
    (hC:iteratedDeriv 2 f 0/2= -c)
    (hK:∀x∈Icc (-d) d,deriv (deriv f) x≤ -k)
    (A:ℕ→ℝ→ℂ)(L:ℕ→ℝ)(hL:Tendsto L atTop atTop)(A0:ℂ)(hA:∀i,ContDiff ℝ 1 (A i))
    (hBound:∀ᶠ i:ℕ in atTop,∀x∈Icc (-d) d,‖A i x‖≤M ∧ ‖deriv (A i) x‖≤M)
    (hLim:∀z:ℝ,Tendsto (fun i=>A i (z/L i)) atTop (𝓝 A0)):
    Tendsto (fun i:ℕ=>(L i:ℂ)*(∫x in -d..d,glideStationaryIntegrand f A L i x)) atTop
      (𝓝 (A0*((Real.sqrt c:ℂ)⁻¹*actualFresnelConstant))):=by
  let a:ℂ:=A0*((Real.sqrt c:ℂ)⁻¹*actualFresnelConstant)
  let g:ℝ→ℂ:=fun R=>A0*(∫z in -R..R,actualPhaseExp (fun y=> -c*y^2) z)
  have hG:Tendsto g atTop (𝓝 a):=(actualStationary_quadratic_limit hc).const_mul _
  rw [Metric.tendsto_atTop] at hG
  rw [Metric.tendsto_nhds]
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
  have hLocal:=glideStationary_local_limit hf h0 A L hL A0 (fun i=>(hA i).continuous) hd
    (hBound.mono (fun i hi x hx=>(hi x hx).1)) hLim hR0
  rw [hC,Metric.tendsto_nhds] at hLocal
  filter_upwards [hL.eventually_ge_atTop (max 1 (R/d)),hBound,hLocal (e/3) (by positivity)] with i hi hBi h2
  have hL1:1≤L i:=(le_max_left _ _).trans hi
  have hL0:0<L i:=zero_lt_one.trans_le hL1
  have hSize:R/L i≤d:=by
    apply (div_le_iff₀ hL0).2
    have H:R/d≤L i:=(le_max_right (1:ℝ) (R/d)).trans hi
    simpa [mul_comm] using (div_le_iff₀ hd).mp H
  have hE:=actualStationary_outer_error hd hk hL0 hR0 hM hSize hf h0 hK (fun _=>A i) (fun _=>hA i) hBi
  have h3:=hT R hR1
  change dist ((L i:ℂ)*(∫x in -d..d,glideStationaryIntegrand f A L i x)) a<e
  have h1:dist ((L i:ℂ)*(∫x in -d..d,glideStationaryIntegrand f A L i x))
      (∫z in -R..R,glideStationaryIntegrand f A L i (z/L i))<e/3:=by
    rw [dist_eq_norm];exact hE.trans_lt hR3
  have h2':dist (∫z in -R..R,glideStationaryIntegrand f A L i (z/L i)) (g R)<e/3:=h2
  have H:=dist_triangle ((L i:ℂ)*(∫x in -d..d,glideStationaryIntegrand f A L i x))
    (∫z in -R..R,glideStationaryIntegrand f A L i (z/L i)) a
  have H2:=dist_triangle (∫z in -R..R,glideStationaryIntegrand f A L i (z/L i)) (g R) a
  linarith

theorem glideFractional_stationary_sequence {α M:ℝ}(hα:0<α)(hα1:α<1)(hM:0≤M)
    (A:ℕ→ℝ→ℂ)(L:ℕ→ℝ)(hL:Tendsto L atTop atTop)(A0:ℂ)(hA:∀i,ContDiff ℝ 1 (A i))
    (hBound:∀ᶠ i:ℕ in atTop,∀x∈Icc (-1/4) (1/4),‖A i x‖≤M ∧ ‖deriv (A i) x‖≤M)
    (hLim:∀z:ℝ,Tendsto (fun i=>A i (z/L i)) atTop (𝓝 A0)):
    Tendsto (fun i:ℕ=>(L i:ℂ)*(∫x in -1/4..1/4,A i x*
      actualPhaseExp (fun y=>(L i)^2*(actualFractionalStationaryRaw α y-(1-α))) x)) atTop
      (𝓝 (A0*((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant))):=by
  let k:=α*(1-α)*(5/4:ℝ)^(α-2)
  have hk:0<k:=by dsimp[k];positivity
  have hc:0<α*(1-α)/2:=by positivity
  have h2:iteratedDeriv 2 (actualFractionalStationaryPhase α) 0/2= -(α*(1-α)/2):=by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,
      actualFractionalStationaryPhase_second α (x:=0) (by norm_num)]
    simp;ring
  have hK:∀x∈Icc (-(1/4):ℝ) (1/4),deriv (deriv (actualFractionalStationaryPhase α)) x≤ -k:=by
    intro x hx
    have hX:|x| <1/2:=abs_lt.mpr (by constructor <;> linarith [hx.1,hx.2])
    rw [actualFractionalStationaryPhase_second α hX]
    have H:0<1+x:=by linarith [hx.1]
    have H':1+x≤5/4:=by linarith [hx.2]
    have hh:=Real.rpow_le_rpow_of_nonpos H H' (show α-2≤0 by linarith)
    have HH:=mul_le_mul_of_nonneg_left hh (show 0≤α*(1-α) by positivity)
    dsimp[k];linarith only [HH]
  have hNeg: (-(1/4):ℝ)=-1/4:=by ring
  have H:=glideStationary_sequence (d:=1/4) (by norm_num) hk hc hM
    (actualFractionalStationaryPhase_smooth α) (actualFractionalStationaryPhase_first α) h2 hK A L hL A0 hA (by simpa only [hNeg] using hBound) hLim
  apply H.congr'
  apply Eventually.of_forall
  intro i
  change (L i:ℂ)*(∫x in -(1/4)..1/4,glideStationaryIntegrand (actualFractionalStationaryPhase α) A L i x)=_
  simp only [hNeg]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have hX:|x| <1/2:=by
    rw [uIcc_of_le (by norm_num : (-1/4:ℝ)≤1/4)] at hx
    exact abs_lt.mpr (by constructor <;> linarith [hx.1,hx.2])
  have hZ:actualFractionalStationaryPhase α 0=1-α:=by
    rw [actualFractionalStationaryPhase_value α (x:=0) (by norm_num)]
    simp [actualFractionalStationaryRaw]
  unfold glideStationaryIntegrand actualPhaseExp
  dsimp only
  rw [actualFractionalStationaryPhase_value α hX,hZ]

end
end R532
