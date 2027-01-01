module
public import Gap.Recovery.Section8.ActualM20BeforeScalarVolumeDual
public import Gap.Recovery.Section8.ActualM20BeforeScalarSmall
public import Gap.Recovery.Section8.ActualM23TransportMarkerScalar
public import Gap.Recovery.ActualPhaseP31BeforeTransport
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Rough
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 3500000 in
theorem actual_M23_before_scalar_marker_small (B:Transport.Range Q c C T){r δ M B₀ L:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)
    (B':Transport.Range Q (c*Real.exp (-L)) (C*Real.exp L) T)(hδ:0<δ)(hM:0≤M)(hB₀:0≤B₀)
    {Y:ℝ→Amb n→ℝ}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
    (N:ℝ→ℝ)(hN:Integrable (fun t=>(N t)^2) (logTime T))(hDual:∀ᵐt∂logTime T,0≤N t∧DualBound t (ρ*Y t) (N t))
    (G:ℝ→Lp ℝ 2 (weighted ρ))(hG:∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,|G t x|≤B₀)
    (hGW:∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,(G t x)^2≤M*Q.weight x):
    let U t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (G t)
    let V t x:=s⁻¹*integrateHeat (r*t) (weighted ρ) (Y t) x
    (∫⁻t,((∫⁻x,ENNReal.ofReal ((roundH2Value (U t) x)^2*V t x^2)∂weighted ρ)+ENNReal.ofReal (δ*s)*
      (∫⁻x,ENNReal.ofReal (‖roundH2Gradient (U t) x‖^2*V t x^2)∂round n))∂logTime T)≤
      ENNReal.ofReal M*(ENNReal.ofReal (4*massConstant (C*Real.exp L)*r^Comparison.gainExponent/(1-Real.exp (-1))/s)*ENNReal.ofReal (∫t,(N t)^2∂logTime T)+
        ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2))*r^(2*gainExponent))*sourceCost Q T Y)+
      ENNReal.ofReal (4*δ*B₀^2)*ENNReal.ofReal (4/s)*ENNReal.ofReal (∫t,(N t)^2∂logTime T):=by
  intro U V
  let τ:=weighted ρ
  let μ:=logTime T
  let _ : IsFiniteMeasure Q.law:=law_finite Q B.hs.le
  obtain ⟨g,hg⟩:=Rough.borel_exists B hY.aestronglyMeasurable hBand
  have hRep:=hg.rep
  have hSrc:=hg.source B hFin
  have hCost:=hg.time_cost B hFin
  let μR:=fun t=>∫⁻x,‖V t x‖ₑ^2∂Q.law
  have hVm:Measurable (Function.uncurry V):=(M20_scalar_heat_joint pair r hY).const_mul s⁻¹
  have hRm:Measurable μR:=((hVm.enorm.pow_const 2).lintegral_prod_right')
  have hTr:=actual_M20_before_scalar_small B hr hL B' hY hBand hFin N hN hDual
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hAC:round n≪τ:=Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hPt:∀ᵐt∂μ,((∫⁻x,ENNReal.ofReal ((roundH2Value (U t) x)^2*V t x^2)∂τ)+ENNReal.ofReal (δ*s)*
      (∫⁻x,ENNReal.ofReal (‖roundH2Gradient (U t) x‖^2*V t x^2)∂round n))≤
      ENNReal.ofReal M*μR t+ENNReal.ofReal (4*δ*B₀^2)*ENNReal.ofReal (4/s*(N t)^2):=by
    filter_upwards [Comparison.ae_time T,hG,hGW,hRep,hSrc,hDual] with t ht hgt hwt hrep hsrc hD
    have hLp:MemLp (ρ*g t) 2 (round n):=by
      apply (memLp_two_iff_integrable_sq (pair.1.continuous.measurable.mul hsrc.meas).aestronglyMeasurable).mpr
      exact (slice_square B.hs hsrc (Q.weight_bounded B.hs.le).2.2).1
    have hD':DualBound t (ρ*g t) (N t):=by
      intro z hz
      have hEq:(∫x,(ρ*g t) x*z x∂round n)=∫x,(ρ*Y t) x*z x∂round n:=by
        apply integral_congr_ae
        filter_upwards [hAC.ae_le hrep] with x hx
        change ρ x*g t x*z x=ρ x*Y t x*z x
        rw [hx]
      rw [hEq];exact hD.2 z hz
    obtain ⟨dV,hdV,hDV⟩:=actual_M20_before_scalar_volume_dual_at B ht hr hrep.symm hsrc hLp hD.1 hD'
    have he:4*(N t)^2/s=4/s*(N t)^2:=by ring
    rw [he] at hDV
    have hb:=actual_M23_transport_marker_scalar (Q:=Q) B.hs hδ hM hB₀ (G t) hgt hwt hdV
    exact hb.trans (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hDV)))
  refine (lintegral_mono_ae hPt).trans ?_
  have hMe:Measurable (fun t=>ENNReal.ofReal M*μR t):=hRm.const_mul _
  rw [lintegral_add_left hMe,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.ofReal_mul (show 0≤4/s from div_nonneg (by norm_num) B.hs.le)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←ofReal_integral_eq_lintegral_ofReal hN (ae_of_all _ fun _=>sq_nonneg _)]
  rw [mul_assoc (ENNReal.ofReal (4*δ*B₀^2))]
  exact add_le_add (mul_le_mul' le_rfl hTr) le_rfl
end YauGap.Recovery
