module
public import Gap.Recovery.Section8.ActualM23GeneralAccumulatedWedgeRow
public import Gap.Recovery.Section8.M23SpatialMarginalBound
public import Gap.Recovery.Section10.PhaseWedgeJoint
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
set_option maxHeartbeats 1000000 in
theorem actual_M23_general_accumulated_wedge_integral {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
      (Q:CommonPhysicalSources hn p pair s ι)(B:Transport.Range Q c C T)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      {M:ℝ}(J:M23GeneralSources Q c C T M)
      (Y:Amb n→Amb n)(hY:Measurable Y){b:ℝ}(hb:b∈Ioc 0 1),
      (∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y x))
        (∫t,(∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A (J.g t) l x)∂logTime T)‖^2)∂round n)≤
          ENNReal.ofReal (M^2*D*s*b^(49/100:ℝ)/b)*
            (∫⁻t,(∫⁻β in Ioc (b/2) b,∫⁻x,ENNReal.ofReal (wedgeDensity n (β*t) ρ A (J.v t) x (Y x))∂round n)∂logTime T):=by
  obtain ⟨D,hD,hRow⟩:=actual_M23_general_accumulated_wedge_row hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair ι Q B hSmall M J Y hY b hb
  let q β t x:=wedgeDensity n (β*t) ρ A (J.v t) x (Y x)
  let U:=Ioc (b/2) b
  let ν:=volume.restrict U
  let μ:=logTime T
  let K:=M^2*D*s*b^(49/100:ℝ)/b
  have hK:0≤K:=div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M) hD) B.hs.le) (Real.rpow_nonneg hb.1.le _)) hb.1.le
  have hqm:Measurable (fun e:(ℝ×ℝ)×Amb n=>q e.1.1 e.1.2 e.2):=
    phase_wedge_density_joint pair (Y:=fun (_:ℝ) x=>Y x) J.vm (hY.comp measurable_snd)
  have hQI:∀ᵐx∂round n,Integrable (fun t=>∫β,q β t x∂ν) μ:=
    (round_support n).mono fun x hx=>M23WedgeAngle_integrable B J hb x hx (Y x)
  have hQF:∀ᵐx∂round n,∀ᵐt∂μ,Integrable (fun β=>q β t x) ν∧0≤ᵐ[ν](fun β=>q β t x):=by
    filter_upwards [round_support n] with x hx
    filter_upwards [Comparison.ae_time T] with t ht
    exact M23WedgeAngle_fraction B J hb ht.1 x hx (Y x)
  let f x:=‖bivector (sphereBivector n x (Y x))
    (∫t,(∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A (J.g t) l x)∂μ)‖^2
  have hP:∀ᵐx∂round n,f x≤K*(∫t,(∫β,q β t x∂ν)∂μ):=by
    filter_upwards [round_support n] with x hx
    exact hRow hn Q B hSmall J hb x hx (Y x)
  exact M23_spatial_marginal_bound (round n) μ ν q hqm hQI hQF f K hK hP
end YauGap.Recovery
