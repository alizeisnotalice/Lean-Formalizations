module
public import Gap.Recovery.Section10.ActualCommonM21GradientIntegral
public import Gap.Recovery.Section10.PhaseWeightedGradientCostContinuous
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {Q:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
set_option maxHeartbeats 2600000 in
theorem actual_common_M21_lower_graph_limit (B:Transport.Range Q c C T){f:ℝ→ℝ}(J:ActualP31CommonJet B f)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1):
    Tendsto (fun N:ℕ=>∫t,actualP31CommonGraph J (shortDyadicFraction h N) t∂logTime T) atTop (𝓝 0):=by
  obtain ⟨a,ha,hcut⟩:=actual_P31_common_late_cutoff B
  let μ:=logTime T
  let ν:=μ.restrict (Ioi a)
  let _ : IsFiniteMeasure ν:=actual_P31_late_logtime_finite B.hT ha
  let F N t:=actualP31CommonGraph J (shortDyadicFraction h N) t
  have hβ(N:ℕ):shortDyadicFraction h N∈Ioc (0:ℝ) 1:=⟨shortDyadicFraction_pos hh.1 N,(shortDyadicFraction_le hh.1 N).trans hh.2⟩
  have hZero(N:ℕ)(t:ℝ)(ht:t∈Ioc 0 T)(hta:t≤a):F N t=0:=by
    have he:actualP31CommonChargeLp J t=0:=by
      apply Lp.ext
      filter_upwards [round_support n,(actualP31CommonCharge_memLp J t).coeFn_toLp,Lp.coeFn_zero ℝ 2 (round n)] with x hx he hz
      change actualP31CommonChargeLp J t x=actualP31CommonCharge J t x at he
      rw [he,hz,actualP31CommonCharge,ite_eq_left ht,(J.support t ht x (hcut t ht hta x hx)).1,mul_zero]
      rfl
    simp [F,actualP31CommonGraph,he]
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
  have hρ:0<p.upper:=by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x:=(0:Amb n)) (r:=Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact p.lower_pos.trans_le ((p.lower_le _ (mem_sphere_zero_iff_norm.mp hx)).trans (p.le_upper _ (mem_sphere_zero_iff_norm.mp hx)))
  have hCharge(t:ℝ)(ht:t∈Ioc 0 T):‖actualP31CommonChargeLp J t‖≤2*p.upper:=by
    have hV:∀ᵐx∂round n,‖actualP31CommonChargeLp J t x‖≤2*p.upper:=by
      filter_upwards [round_support n,(actualP31CommonCharge_memLp J t).coeFn_toLp] with x hx he
      change actualP31CommonChargeLp J t x=actualP31CommonCharge J t x at he
      rw [he,actualP31CommonCharge,ite_eq_left ht,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pair.2.2.2 x hx).1.le,abs_of_nonneg (J.bounded t x).1]
      exact (mul_le_mul (p.le_upper x hx) (J.bounded t x).2 (J.bounded t x).1 hρ.le).trans_eq (mul_comm _ _)
    have h₁:measureUnivNNReal (round n)=1:=by simp [measureUnivNNReal]
    simpa only [h₁,NNReal.coe_one,Real.one_rpow,one_mul] using Lp.norm_le_of_ae_bound (by positivity :0≤2*p.upper) hV
  have hDom(N:ℕ):∀ᵐt∂ν,‖F N t‖≤s⁻¹*(M*(2*p.upper)):=by
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T)] with t ht
    have hβT:shortDyadicFraction h N*t≤1:=(mul_le_of_le_one_left ht.1.le (hβ N).2).trans (ht.2.trans hT)
    unfold F actualP31CommonGraph
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le)]
    exact mul_le_mul_of_nonneg_left ((hMB _ (max_le_iff.mpr ⟨by norm_num,hβT⟩) _).trans (mul_le_mul_of_nonneg_left (hCharge t ht) hM)) (inv_nonneg.mpr B.hs.le)
  have hLim:∀ᵐt∂ν,Tendsto (fun N=>F N t) atTop (𝓝 0):=by
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T)] with t ht
    let b N:=shortDyadicFraction h N*t
    have hb N:0<b N:=mul_pos (shortDyadicFraction_pos hh.1 N) ht.1
    have he:Tendsto b atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.2 ⟨by simpa only [b,zero_mul] using (shortDyadicFraction_tendsto h).mul_const t,Eventually.of_forall hb⟩
    have hG:Tendsto (fun N=>roundPrimitiveGraphMap hn (le_max_left 0 (b N)) (actualP31CommonChargeLp J t)) atTop (𝓝 0):=by
      have hE(N:ℕ):roundPrimitiveGraphMap hn (le_max_left 0 (b N)) (actualP31CommonChargeLp J t)=roundPrimitiveGraphMap hn (le_max_left 0 (b N)) (actualP31CommonChargeLp J t):=rfl
      exact (roundPrimitiveGraphMap_initial hn (actualP31CommonChargeLp J t)).comp he
    simpa only [F,actualP31CommonGraph,b,smul_zero] using hG.const_smul s⁻¹
  have hLim':∀ᵐt∂ν,Tendsto (fun N=>F N t) atTop (𝓝 (0:RoundDomain n)):=hLim
  have he:=tendsto_integral_of_dominated_convergence (fun _:ℝ=>s⁻¹*(M*(2*p.upper)))
    (fun N=>(actualP31CommonGraph_stronglyMeasurable J).aestronglyMeasurable) (integrable_const _) hDom hLim'
  simpa only [integral_zero] using he
end YauGap.Recovery
