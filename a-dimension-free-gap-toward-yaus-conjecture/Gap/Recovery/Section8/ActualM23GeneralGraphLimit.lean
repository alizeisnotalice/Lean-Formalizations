module
public import Gap.Recovery.Section8.ActualM23GeneralGraph
public import Gap.Angular.ShortDyadicPrimitive
public import Gap.Recovery.Section10.PhaseWeightedGradientCostContinuous
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {ι:Type*}{Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 2600000 in
theorem actual_M23_general_lower_graph_limit (B:Transport.Range Q c C T){M₀:ℝ}(J:M23GeneralSources Q c C T M₀)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1):
    Tendsto (fun N:ℕ=>∫t,J.graph B (shortDyadicFraction h N) t∂logTime T) atTop (𝓝 0):=by
  obtain ⟨a,ha,hcut⟩:=J.loadLp_early B
  let μ:=logTime T
  let ν:=μ.restrict (Ioi a)
  let _ : IsFiniteMeasure ν:=actual_P31_late_logtime_finite B.hT ha
  let F N t:=J.graph B (shortDyadicFraction h N) t
  have hβ(N:ℕ):shortDyadicFraction h N∈Ioc (0:ℝ) 1:=⟨shortDyadicFraction_pos hh.1 N,(shortDyadicFraction_le hh.1 N).trans hh.2⟩
  have hZero(N:ℕ)(t:ℝ)(ht:t∈Ioc 0 T)(hta:t≤a):F N t=0:=by
    simp [F,M23GeneralSources.graph,hcut t ht hta]
  have hEq(N:ℕ):(∫t,F N t∂μ)=∫t,F N t∂ν:=by
    rw [←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [Comparison.ae_time T] with t ht
    by_cases hta:t∈Ioi a
    · rw [indicator_of_mem hta]
    · rw [indicator_of_notMem hta,hZero N t ht (le_of_not_gt hta)]
  change Tendsto (fun N=>∫t,F N t∂μ) atTop (𝓝 0)
  simp_rw [hEq]
  obtain ⟨M,hM,hMB⟩:=actual_round_primitive_graph_bound hn
  obtain ⟨P,hP,hCharge⟩:=J.loadLp_norm_bound B
  have hDom(N:ℕ):∀ᵐt∂ν,‖F N t‖≤s⁻¹*(M*P):=by
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T)] with t ht
    have hβT:shortDyadicFraction h N*t≤1:=(mul_le_of_le_one_left ht.1.le (hβ N).2).trans (ht.2.trans hT)
    unfold F M23GeneralSources.graph
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le)]
    exact mul_le_mul_of_nonneg_left ((hMB _ (max_le_iff.mpr ⟨by norm_num,hβT⟩) _).trans (mul_le_mul_of_nonneg_left (hCharge t) hM)) (inv_nonneg.mpr B.hs.le)
  have hLim:∀ᵐt∂ν,Tendsto (fun N=>F N t) atTop (𝓝 0):=by
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T)] with t ht
    let b N:=shortDyadicFraction h N*t
    have hb N:0<b N:=mul_pos (shortDyadicFraction_pos hh.1 N) ht.1
    have he:Tendsto b atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.2 ⟨by simpa only [b,zero_mul] using (shortDyadicFraction_tendsto h).mul_const t,Eventually.of_forall hb⟩
    have hG:Tendsto (fun N=>roundPrimitiveGraphMap hn (le_max_left 0 (b N)) (J.loadLp B t)) atTop (𝓝 0):=by
      have hE(N:ℕ):roundPrimitiveGraphMap hn (le_max_left 0 (b N)) (J.loadLp B t)=roundPrimitiveGraphMap hn (le_max_left 0 (b N)) (J.loadLp B t):=rfl
      exact (roundPrimitiveGraphMap_initial hn (J.loadLp B t)).comp he
    simpa only [F,M23GeneralSources.graph,b,smul_zero] using hG.const_smul s⁻¹
  have hLim':∀ᵐt∂ν,Tendsto (fun N=>F N t) atTop (𝓝 (0:RoundDomain n)):=hLim
  have he:=tendsto_integral_of_dominated_convergence (fun _:ℝ=>s⁻¹*(M*P))
    (fun N=>(J.graph_stronglyMeasurable B).aestronglyMeasurable) (integrable_const _) hDom hLim'
  simpa only [integral_zero] using he
end YauGap.Recovery
