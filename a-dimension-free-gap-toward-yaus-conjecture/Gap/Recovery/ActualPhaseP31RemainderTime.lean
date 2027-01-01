module
public import Gap.Recovery.ActualPhaseP31CommonBorelJets
public import Gap.Recovery.ActualPhaseP31M18Projection
public import Gap.Recovery.ActualPhaseP31AccumulatedFields
public import Gap.Endpoint.TimeFubiniPairing
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

set_option maxHeartbeats 1900000 in
theorem actual_P31_remainder_projection_at
    (W:ActualP31CommonJet B f){h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1)
    (Z:CommonOrderSquareTensorData (T:=T) (h:=h) X f){t:ℝ}(ht:t∈Ioc 0 T):
    let v:=actualP31CommonGraph W h t
    (localSymProjection n (Z.tensor t):Amb n→TensorCoordinates n)=ᵐ[round n]
      fun x=>Geometry.tensorCoordinates (s • roundH2Hess v x+(ρ x*W.val t x) • complement A x-P31rotatedNormal W h t x):=by
  intro v
  let g:=W.val t
  let hF:=actualP31CommonSourceLp W t ht
  let u:=closedRecoveryPrimitive hn (mul_nonneg hh.1.le ht.1.le) hF
  have hM:∀x,‖x‖=Real.sqrt n→|ρ x*g x|≤2*p.upper:=by
    intro x hx
    rw [abs_mul,abs_of_nonneg (pair.2.2.2 x hx).1.le,abs_of_nonneg (W.bounded t x).1]
    have hP:0≤p.upper:=(p.lower_pos.trans_le (p.lower_le x hx)).le.trans (p.le_upper x hx)
    exact (mul_le_mul (p.le_upper x hx) (W.bounded t x).2 (W.bounded t x).1 hP).trans_eq (mul_comm _ _)
  have hTest(R:SmoothSymTangentTensorFields n):⟪Z.tensor t,smoothSymTangentToLp R⟫_ℝ=
      ∫x,(ρ x*g x)*localTensorScalarTest hn (h*t) A R x∂round n:=by
    rw [(Z.instantaneous t ht).2 R]
    apply integral_congr_ae
    have h := (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le ((Z.density_eq t ht).trans (W.val_eq t ht).symm)
    filter_upwards [h] with x hx
    rw [hx]
  have hR:=actual_recovery_M18_remainder_projection hn pair (Measurable.of_uncurry_left W.measurable_val)
    (W.weak t ht) hF (mul_pos hh.1 ht.1) (show h*t≤1 from
      (mul_le_of_le_one_left ht.1.le hh.2).trans (ht.2.trans hT)) hM (Z.tensor t) hTest
  have hV:v=s⁻¹ • u:=actualP31CommonGraph_at W hh.1 ht
  have hH:roundH2Hess v=s⁻¹ • roundH2Hess u:=by rw [hV,map_smul]
  filter_upwards [hR,Lp.coeFn_smul s⁻¹ (roundH2Hess u)] with x hx he
  rw [hH,he,Pi.smul_apply,smul_smul,mul_inv_cancel₀ B.hs.ne',one_smul]
  exact hx

theorem P31_finite_bochner_L2_ae {Ω V:Type*}[MeasurableSpace Ω]{μ:Measure Ω}[SFinite μ]
    [NormedAddCommGroup V][InnerProductSpace ℝ V][CompleteSpace V]
    {ν:Measure ℝ}[IsFiniteMeasure ν]
    {F:Ω×ℝ→V}(hF:MemLp F 2 (μ.prod ν))
    (q:ℝ→Lp V 2 μ)(hq:∀ᵐt∂ν,⇑(q t)=ᵐ[μ]fun x=>F (x,t))
    (hI:Integrable q ν):
    ⇑(∫t,q t∂ν)=ᵐ[μ]fun x=>∫t,F (x,t)∂ν:=by
  have hW:=P31_finite_memLp_integral F hF
  have he:(∫t,q t∂ν)=hW.toLp _:=by
    apply ext_inner_left ℝ
    intro z
    rw [←integral_inner hI]
    exact (finite_time_inner_fubini μ ν hF z q hq hW).2.symm
  rw [he]
  exact hW.coeFn_toLp

end YauGap.Recovery
