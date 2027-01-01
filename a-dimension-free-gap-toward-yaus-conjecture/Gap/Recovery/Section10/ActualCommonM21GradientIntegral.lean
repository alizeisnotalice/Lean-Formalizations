module
public import Gap.Recovery.Section10.FiniteTimeVectorIntegral
public import Gap.Recovery.Section10.PhaseAnnulusGradientUniform
public import Gap.Recovery.ActualPhaseP31PrimitiveLate
public import Gap.Recovery.Section10.ActualCommonM21Before
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {Q:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}

def commonM21TruncatedGraph {B:Transport.Range Q c C T}{f:ℝ→ℝ}(J:ActualP31CommonJet B f)(h β t:ℝ):RoundDomain n:=
  s • (actualP31CommonGraph J h t-actualP31CommonGraph J β t)

theorem commonM21TruncatedGraph_integrable (B:Transport.Range Q c C T){f:ℝ→ℝ}(J:ActualP31CommonJet B f)
    {h β:ℝ}(hh:h∈Ioc 0 1)(hβ:β∈Ioc 0 1)(hT:T≤1):Integrable (commonM21TruncatedGraph J h β) (logTime T):=
  Integrable.smul s ((actual_P31_common_graph_log_integrable B J hh hT).sub (actual_P31_common_graph_log_integrable B J hβ hT))

set_option maxHeartbeats 3100000 in
theorem actual_common_M21_truncated_gradient_integral (B:Transport.Range Q c C T){f:ℝ→ℝ}(J:ActualP31CommonJet B f)
    {h β:ℝ}(hh:h∈Ioc 0 1)(hβ:β∈Ioc 0 h)(hT:T≤1):
    (∀ᵐx∂round n,Integrable (fun t=>gradS (fun y=>∫v in β*t..h*t,heatApply (kernel n) v (fun z=>ρ z*J.val t z) y) x) (logTime T))∧
    roundH2Gradient (∫t,commonM21TruncatedGraph J h β t∂logTime T)=ᵐ[round n]
      fun x=>∫t,gradS (fun y=>∫v in β*t..h*t,heatApply (kernel n) v (fun z=>ρ z*J.val t z) y) x∂logTime T:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let g:=J.val
  let μ:=logTime T
  obtain ⟨a,ha,hcut⟩:=actual_P31_common_late_cutoff B
  let ν:=μ.restrict (Ioi a)
  let _ : IsFiniteMeasure ν:=actual_P31_late_logtime_finite B.hT ha
  let F t:=commonM21TruncatedGraph J h β t
  have hF:Integrable F μ:=commonM21TruncatedGraph_integrable B J hh ⟨hβ.1,hβ.2.trans hh.2⟩ hT
  let V t:=roundH2Gradient (F t)
  let G t x:=gradS (fun y=>∫v in β*t..h*t,heatApply (kernel n) v (fun z=>ρ z*g t z) y) x
  have hGi(t:ℝ):Integrable (g t) τ:=by
    apply Integrable.of_bound (Measurable.of_uncurry_left J.measurable_val).aestronglyMeasurable 2
    exact ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (J.bounded t x).1];exact (J.bounded t x).2
  have hG₂(t:ℝ):MemLp (fun x=>ρ x*g t x) 2 (round n):=by
    apply MemLp.of_bound (pair.1.continuous.measurable.mul (Measurable.of_uncurry_left J.measurable_val)).aestronglyMeasurable (p.upper*2)
    filter_upwards [round_support n] with x hx
    change ‖ρ x*g t x‖≤p.upper*2
    rw [norm_mul,Real.norm_of_nonneg (pair.2.2.2 x hx).1.le,Real.norm_of_nonneg (J.bounded t x).1]
    exact mul_le_mul (p.le_upper x hx) (J.bounded t x).2 (J.bounded t x).1 ((pair.2.2.2 x hx).1.le.trans (p.le_upper x hx))
  obtain ⟨U,hU,hUE⟩:=phase_annular_gradient_borel hn pair J.measurable_val hGi hG₂ (fun t=>β*t) (fun t=>h*t)
    (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hUG(t:ℝ)(ht:t∈Ioc 0 T)(x:Amb n):U (t,x)=G t x:=hUE t (mul_pos hβ.1 ht.1) (mul_le_mul_of_nonneg_right hβ.2 ht.1.le) x
  have hVG(t:ℝ)(ht:t∈Ioc 0 T):V t=ᵐ[round n]G t:=by
    unfold V F commonM21TruncatedGraph
    rw [actualP31CommonGraph_at J hh.1 ht,actualP31CommonGraph_at J hβ.1 ht]
    unfold actualP31CommonPrimitive closedRecoveryPrimitive
    rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ B.hs.ne',one_smul,one_smul]
    exact roundPrimitiveGraphMap_gradient_difference hn (mul_pos hβ.1 ht.1) (mul_le_mul_of_nonneg_right hβ.2 ht.1.le) (actualP31CommonSourceLp J t ht)
  obtain ⟨K,hK,hKB⟩:=phase_annular_gradient_uniform hn pair (a:=β*a) (l:=T) (mul_pos hβ.1 ha)
  have hGB(t:ℝ)(ht:t∈Ioc 0 T)(hta:a<t)(x:Amb n)(hx:‖x‖=Real.sqrt n):‖G t x‖≤K:=
    hKB (hGi t) (hG₂ t) (ae_of_all _ fun y=>by rw [Real.norm_of_nonneg (J.bounded t y).1];exact (J.bounded t y).2)
      (mul_le_mul_of_nonneg_left hta.le hβ.1.le) (mul_le_mul_of_nonneg_right hβ.2 ht.1.le) ((mul_le_of_le_one_left ht.1.le hh.2).trans ht.2) hx
  let U₀(z:ℝ×Amb n):=if ‖U z‖≤K then U z else 0
  have hU₀:Measurable U₀:=hU.ite (measurableSet_le hU.norm measurable_const) measurable_const
  have hUB(z:ℝ×Amb n):‖U₀ z‖≤K:=by unfold U₀;split <;> simp_all only [norm_zero]
  have hLate:∀ᵐ t∂ν,V t=ᵐ[round n] fun x=>U₀ (t,x):=by
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T),ae_restrict_mem measurableSet_Ioi] with t ht hta
    filter_upwards [hVG t ht,round_support n] with x hx hxS
    rw [hx]
    unfold U₀
    rw [hUG t ht x,if_pos (hGB t ht hta x hxS)]
  have hVInt:Integrable V ν:=roundH2Gradient.integrable_comp hF.integrableOn
  have hRepr:=finite_time_vector_L2_integral_ae (round n) ν U₀ hU₀ hUB V hVInt hLate
  have hEarly(t:ℝ)(ht:t∈Ioc 0 T)(hta:t≤a):actualP31CommonChargeLp J t=0:=by
    apply Lp.ext
    filter_upwards [round_support n,(actualP31CommonCharge_memLp J t).coeFn_toLp,Lp.coeFn_zero ℝ 2 (round n)] with x hx he hz
    change actualP31CommonChargeLp J t x=actualP31CommonCharge J t x at he
    rw [he,hz,actualP31CommonCharge,ite_eq_left ht,(J.support t ht x (hcut t ht hta x hx)).1,mul_zero]
    rfl
  have hFZero(t:ℝ)(ht:t∈Ioc 0 T)(hta:t≤a):F t=0:=by simp [F,commonM21TruncatedGraph,actualP31CommonGraph,hEarly t ht hta]
  have hGZero(t:ℝ)(ht:t∈Ioc 0 T)(hta:t≤a)(x:Amb n):G t x=0:=by
    have he:(fun y=>ρ y*g t y)=ᵐ[round n]0:=by
      filter_upwards [round_support n] with y hy
      change ρ y*J.val t y=0
      rw [(J.support t ht y (hcut t ht hta y hy)).1,mul_zero]
    unfold G
    rw [round_annular_heat_gradient_weak hn (mul_pos hβ.1 ht.1) (mul_le_mul_of_nonneg_right hβ.2 ht.1.le) (hG₂ t)]
    rw [intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right hβ.2 ht.1.le)]
    rw [←integral_zero (G:=Amb n) (μ:=volume.restrict (Ioc (β*t) (h*t)))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv₀:0<v:=(mul_pos hβ.1 ht.1).trans hv.1
    rw [heatApply_congr_ae_of_ne_zero (kernel n) hv₀.ne' he]
    have hz:heatApply (kernel n) v (0:Amb n→ℝ)=0:=by funext y;simp [heatApply,hv₀.ne']
    rw [hz]
    unfold gradS
    rw [show _root_.gradient (0:Amb n→ℝ) x=0 from gradient_const x 0,map_zero]
  have hFInt:(∫t,F t∂μ)=∫t,F t∂ν:=by
    rw [←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [Comparison.ae_time T] with t ht
    by_cases hta:t∈Ioi a
    · simp [indicator_of_mem hta]
    · rw [indicator_of_notMem hta,hFZero t ht (le_of_not_gt hta)]
  have hIntP(x:Amb n)(hx:‖x‖=Real.sqrt n): (fun t=>G t x)=ᵐ[μ](Ioi a).indicator (fun t=>U₀ (t,x)):=by
    filter_upwards [Comparison.ae_time T] with t ht
    by_cases hta:t∈Ioi a
    · rw [indicator_of_mem hta]
      unfold U₀
      rw [hUG t ht x,if_pos (hGB t ht hta x hx)]
    · rw [indicator_of_notMem hta,hGZero t ht (le_of_not_gt hta) x]
  have hI(x:Amb n):Integrable (fun t=>U₀ (t,x)) ν:=Integrable.of_bound (hU₀.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable K (ae_of_all _ fun t=>hUB (t,x))
  refine ⟨(round_support n).mono fun x hx=>((integrable_indicator_iff measurableSet_Ioi).mpr (hI x)).congr (hIntP x hx).symm,?_⟩
  change roundH2Gradient (∫t,F t∂μ)=ᵐ[round n] fun x=>∫t,G t x∂μ
  rw [hFInt,←roundH2Gradient.integral_comp_comm hF.integrableOn]
  filter_upwards [hRepr,round_support n] with x hx hxS
  change (∫t,V t∂ν : Lp (Amb n) 2 (round n)) x=∫t,G t x∂μ
  rw [hx,←integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (hIntP x hxS).symm
end YauGap.Recovery
