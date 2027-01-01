module
public import Gap.Recovery.Section10.ActualCommonM21QuadraticCost
public import Gap.Recovery.Section10.ActualCommonM21GradientIntegral
public import Gap.Recovery.Section10.ActualCommonM21AccumulatedNormal
public import Gap.Recovery.Section10.ActualCommonM21TransportAccumulated
public import Gap.Recovery.ActualPhaseP31TransportBorel
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {Q:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}

theorem commonM21_transport_heat_eq (B:Transport.Range Q c C T){f:ℝ→ℝ}(J:ActualP31CommonJet B f)(t u v:ℝ)(x:Amb n):
    (∫l in u..v,fixedSpaceHeat n l (killingCurrent (weakChargeCurrent ρ A (J.grad t))) x)=
    ∫l in u..v,∫y,kernel n l x y•actualP31CommonDerivative J t y∂weighted ρ:=by
  apply intervalIntegral.integral_congr
  intro l hl
  dsimp only
  rw [phase_weighted_integral_smul pair]
  unfold fixedSpaceHeat killingCurrent weakChargeCurrent actualP31CommonDerivative
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change kernel n l x y•sphereBivectorCLM n y (ρ y•A y (J.grad t y))=
    ρ y•(kernel n l x y•sphereBivectorCLM n y (A y (J.grad t y)))
  rw [map_smul,smul_comm]

set_option maxHeartbeats 1000000 in
theorem commonM21_derivative_borel (B:Transport.Range Q c C T){f:ℝ→ℝ}(J:ActualP31CommonJet B f):
    Measurable (Function.uncurry (actualP31CommonDerivative J)):=by
  let arg(q:ℝ×Amb n):Amb n×Amb n:=(q.2,J.grad q.1 q.2)
  have harg:Measurable arg:=measurable_snd.prodMk J.measurable_grad
  have hA:Continuous (fun q:Amb n×Amb n=>sphereBivectorCLM n q.1 (A q.1 q.2)):=bivec_map_continuous pair.2.1.continuous
  change Measurable ((fun q:Amb n×Amb n=>sphereBivectorCLM n q.1 (A q.1 q.2)) ∘ arg)
  exact hA.measurable.comp harg

set_option maxHeartbeats 3200000 in
theorem actual_common_M21_truncated_split (B:Transport.Range Q c C T){f:ℝ→ℝ}(J:ActualP31CommonJet B f)
    (hfB:∀v,|f v|≤1){W:Amb n→ℝ}(hW:Charge W)(hWL:W=ᵐ[weighted ρ]Q.weight)
    (hFin:sourceCost Q T (actualP31CommonDerivative J)≠⊤)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1)(N:ℕ):
    let β:=shortDyadicFraction h N
    let H:=roundH2Gradient (∫t,commonM21TruncatedGraph J h β t∂logTime T)
    (∫⁻x,ENNReal.ofReal (W x*⟪A x (H x),H x⟫_ℝ)∂weighted ρ)≤
    2*(ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*residence c C*h^(2*Comparison.gainExponent))*sourceCost Q T (actualP31CommonDerivative J)+
      (∫⁻x,ENNReal.ofReal (W x*roundBivectorStressQuad n A x
        (∑q∈Finset.range N,∫t,(∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
          normalScoreVector n (weighted ρ) A (J.val t) l x)∂logTime T))∂weighted ρ)):=by
  intro β H
  let τ:=weighted ρ
  let μ:=logTime T
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let a(t:ℝ):=β*t
  let Y:=actualP31CommonDerivative J
  let P x:=∫t,(∫l in a t..h*t,∫y,kernel n l x y•Y t y∂τ)∂μ
  let E x:=∑q∈Finset.range N,∫t,(∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,normalScoreVector n τ A (J.val t) l x)∂μ
  let G t x:=gradS (fun y=>∫v in β*t..h*t,heatApply (kernel n) v (fun z=>ρ z*J.val t z) y) x
  have hβ:β∈Ioc 0 h:=⟨shortDyadicFraction_pos hh.1 N,shortDyadicFraction_le hh.1 N⟩
  obtain ⟨hGI,hH⟩:=actual_common_M21_truncated_gradient_integral B J hh hβ hT
  obtain ⟨hPInt,hPBound⟩:=actual_M20_accumulated_annulus_trace B hh (actual_common_P31_derivative_cost B hfB J).1 (actual_common_P31_derivative_cost B hfB J).2.1 hFin a
    (measurable_const.mul measurable_id) (fun t ht=>⟨mul_pos hβ.1 ht.1,mul_le_mul_of_nonneg_right hβ.2 ht.1.le⟩)
  have hβq(q:ℕ):shortDyadicFraction h q∈Ioc (0:ℝ) 1:=⟨shortDyadicFraction_pos hh.1 q,(shortDyadicFraction_le hh.1 q).trans hh.2⟩
  choose u hu hue hui using fun q:ℕ=>actual_common_M21_annulus_fields B J (hβq q)
  have hUI(q:ℕ)(x:Amb n)(hx:‖x‖=Real.sqrt n):Integrable (fun t=>∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,normalScoreVector n τ A (J.val t) l x) μ:=by
    apply ((hui q x hx).1).congr
    filter_upwards [Comparison.ae_time T] with t ht
    exact hue q t ht.1 x
  have hEeq(q:ℕ)(x:Amb n): (∫t,u q (t,x)∂μ)=∫t,(∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,normalScoreVector n τ A (J.val t) l x)∂μ:=by
    apply integral_congr_ae
    filter_upwards [Comparison.ae_time T] with t ht
    exact hue q t ht.1 x
  have hEm:Measurable E:=by
    unfold E
    simp_rw [←hEeq]
    exact Finset.measurable_sum _ fun q _=>(hu q).stronglyMeasurable.integral_prod_left'.measurable
  obtain ⟨P₀,hP₀,hP₀e⟩:=moving_before_transport_borel (τ:=τ) (commonM21_derivative_borel B J) (a:=a) (l:=fun t=>h*t) (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hPe(x:Amb n):P x=∫t,P₀ (t,x)∂μ:=by
    unfold P
    apply integral_congr_ae
    filter_upwards [Comparison.ae_time T] with t ht
    exact (hP₀e t (mul_le_mul_of_nonneg_right hβ.2 ht.1.le) x).symm
  have hPm:Measurable P:=by
    rw [show P=(fun x=>∫t,P₀ (t,x)∂μ) from funext hPe]
    exact hP₀.stronglyMeasurable.integral_prod_left'.measurable
  have hAC:Q.law≪round n:= (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)
  have hPoint:∀ᵐx∂Q.law,⟪A x (H x),H x⟫_ℝ≤2*(‖P x‖^2+roundBivectorStressQuad n A x (E x)):=by
    filter_upwards [hAC.ae_le hGI,hAC.ae_le hH,hPInt,law_support Q] with x hGIx hHx hPI hx
    have hTangent:⟪H x,x⟫_ℝ=0:=by
      rw [hHx]
      have hEq:⟪∫t,G t x∂μ,x⟫_ℝ=∫t,⟪G t x,x⟫_ℝ∂μ:=by
        rw [real_inner_comm x (∫t,G t x∂μ),show (∫t,⟪G t x,x⟫_ℝ∂μ)=(∫t,⟪x,G t x⟫_ℝ∂μ) from integral_congr_ae (ae_of_all _ fun t=>real_inner_comm _ _)]
        exact ((innerSL ℝ x).integral_comp_comm hGIx).symm
      rw [hEq]
      apply integral_eq_zero_of_ae
      apply ae_of_all
      intro t
      exact proj_tangent hn hx _
    have hSplit:∀ᵐ t∂μ,sphereBivectorCLM n x (G t x)=
        (∫l in a t..h*t,∫y,kernel n l x y•Y t y∂τ)+
        ∑q∈Finset.range N,∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,normalScoreVector n τ A (J.val t) l x:=by
      filter_upwards [Comparison.ae_time T] with t ht
      have hSplit0:=phase_weak_dyadic_killing_split hn pair p (J.weak t ht) hh.1 ht.1 N x
      change sphereBivectorCLM n x (G t x)=_ at hSplit0
      rw [commonM21_transport_heat_eq B J t (shortDyadicFraction h N*t) (h*t) x] at hSplit0
      exact hSplit0
    have hSumInt:Integrable (fun t=>∑q∈Finset.range N,∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,normalScoreVector n τ A (J.val t) l x) μ:=
      integrable_finsetSum _ (fun q _=>hUI q x hx)
    have hExact:sphereBivectorCLM n x (H x)=P x+E x:=by
      rw [hHx,←(sphereBivectorCLM n x).integral_comp_comm hGIx,integral_congr_ae hSplit,integral_add hPI hSumInt,
        integral_finsetSum _ (fun q _=>hUI q x hx)]
    have hQuad:=roundBivectorStressQuad_at_tangent hn pair hx hTangent
    change roundBivectorStressQuad n A x (sphereBivectorCLM n x (H x))=_ at hQuad
    rw [hExact] at hQuad
    exact hQuad.symm.le.trans (roundBivectorStressQuad_split hn pair hx (P x) (E x))
  exact (commonM21_integrated_quadratic_cost B hW hWL H hPm hEm hPoint hPBound).trans_eq (by rw [mul_assoc (ENNReal.ofReal (s^2))])
end YauGap.Recovery
