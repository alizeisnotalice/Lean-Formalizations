module
public import Gap.Recovery.Section8.ActualM20BeforeScalarVolume
public import Gap.Recovery.Section8.ActualM23TransportMarkerScalar
public import Gap.Recovery.ActualPhaseP31BeforeTransport
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Rough
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 3500000 in
theorem actual_M23_before_scalar_marker (B:Transport.Range Q c C T){r δ M B₀:ℝ}(hr:r∈Ioc 0 1)(hδ:0<δ)(hM:0≤M)(hB₀:0≤B₀)
    {Y:ℝ→Amb n→ℝ}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
    (G:ℝ→Lp ℝ 2 (weighted ρ))(hG:∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,|G t x|≤B₀)
    (hGW:∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,(G t x)^2≤M*Q.weight x):
    let U t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (G t)
    let V t x:=s⁻¹*integrateHeat (r*t) (weighted ρ) (Y t) x
    (∫⁻t,((∫⁻x,ENNReal.ofReal ((roundH2Value (U t) x)^2*V t x^2)∂weighted ρ)+ENNReal.ofReal (δ*s)*
      (∫⁻x,ENNReal.ofReal (‖roundH2Gradient (U t) x‖^2*V t x^2)∂round n))∂logTime T)≤
      ENNReal.ofReal ((M*transportConstant C+16*δ*B₀^2*traceConstant C)*r^(49/100:ℝ))*sourceCost Q T Y:=by
  intro U V
  let τ:=weighted ρ
  let μ:=logTime T
  let _ : IsFiniteMeasure Q.law:=law_finite Q B.hs.le
  obtain ⟨g,hg⟩:=Rough.borel_exists B hY.aestronglyMeasurable hBand
  have hRep:=hg.rep
  have hSrc:=hg.source B hFin
  have hCost:=hg.time_cost B hFin
  let μR:=fun t=>∫⁻x,‖V t x‖ₑ^2∂Q.law
  let K:=4*traceConstant C*r^(49/100:ℝ)
  have hK:0≤K:=mul_nonneg (mul_nonneg (by norm_num) (traceConstant_nonneg (B.hc.le.trans B.hcc))) (Real.rpow_nonneg hr.1.le _)
  have hVm:Measurable (Function.uncurry V):=(M20_scalar_heat_joint pair r hY).const_mul s⁻¹
  have hRm:Measurable μR:=((hVm.enorm.pow_const 2).lintegral_prod_right')
  have hTr:(∫⁻t,μR t∂μ)≤ENNReal.ofReal (transportConstant C*r^(2*Comparison.gainExponent))*sourceCost Q T Y:=
    actual_M20_before_trace B hr hY.aestronglyMeasurable hBand hFin
  have hPt:∀ᵐt∂μ,((∫⁻x,ENNReal.ofReal ((roundH2Value (U t) x)^2*V t x^2)∂τ)+ENNReal.ofReal (δ*s)*
      (∫⁻x,ENNReal.ofReal (‖roundH2Gradient (U t) x‖^2*V t x^2)∂round n))≤
      ENNReal.ofReal M*μR t+ENNReal.ofReal (4*δ*B₀^2)*ENNReal.ofReal (K*Components.cost Q (g t)):=by
    filter_upwards [Comparison.ae_time T,hG,hGW,hRep,hSrc] with t ht hgt hwt hrep hsrc
    have hLp:MemLp (ρ*g t) 2 (round n):=by
      apply (memLp_two_iff_integrable_sq (pair.1.continuous.measurable.mul hsrc.meas).aestronglyMeasurable).mpr
      exact (slice_square B.hs hsrc (Q.weight_bounded B.hs.le).2.2).1
    obtain ⟨dV,hdV,hDV⟩:=actual_M20_before_scalar_volume_at B ht hr hrep.symm hsrc hLp
    have hb:=actual_M23_transport_marker_scalar (Q:=Q) B.hs hδ hM hB₀ (G t) hgt hwt hdV
    exact hb.trans (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hDV)))
  refine (lintegral_mono_ae hPt).trans ?_
  have hMe:Measurable (fun t=>ENNReal.ofReal M*μR t):=hRm.const_mul _
  rw [lintegral_add_left hMe,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hC:(∫⁻t,ENNReal.ofReal (K*Components.cost Q (g t))∂μ)=ENNReal.ofReal K*sourceCost Q T Y:=by
    simp_rw [ENNReal.ofReal_mul hK]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←ofReal_integral_eq_lintegral_ofReal hCost.1 (ae_of_all _ fun t=>cost_nonneg Q B.hs.le _),hCost.2,ENNReal.ofReal_toReal hFin]
  rw [hC]
  refine (add_le_add (mul_le_mul' le_rfl hTr) le_rfl).trans ?_
  have hPow:r^(2*Comparison.gainExponent)≤r^(49/100:ℝ):=by unfold Comparison.gainExponent;exact Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by norm_num)
  have hC₀:0≤transportConstant C:=by unfold transportConstant massConstant;have hC:=B.hc.trans_le B.hcc;positivity
  refine (add_le_add (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPow hC₀)) le_rfl)) le_rfl).trans_eq ?_
  rw [←mul_assoc,←mul_assoc,←add_mul,←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul (by positivity:0≤4*δ*B₀^2),
    ←ENNReal.ofReal_add (mul_nonneg hM (mul_nonneg hC₀ (Real.rpow_nonneg hr.1.le _))) (mul_nonneg (by positivity) hK)]
  congr 1;unfold K;ring
end YauGap.Recovery
