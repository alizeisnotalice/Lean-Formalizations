module
public import R532.ActualOtherEdgeLevels
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem otherEdgeKernel_measurable (α N:ℝ):
    Measurable (fun z:ℝ×ℝ=>otherEdgeKernel α N z.1 z.2):=by
  let F:=fun p:(ℝ×ℝ)×ℝ=>actualFractionalIntegrand α otherEdgeWideRoot (N*p.1.2) (N^α*p.1.1) p.2
  have hF:Measurable F:=by
    unfold F actualFractionalIntegrand actualPhaseExp
    have H:Measurable (actualCutoffSquare otherEdgeWideRoot):=otherEdgeWide_smooth.continuous.measurable
    have H':Measurable (fun p:(ℝ×ℝ)×ℝ=>Complex.exp ((N*p.1.2*p.2+N^α*p.1.1*|p.2|^α:ℝ)*Complex.I)):=by fun_prop
    exact (H.comp measurable_snd).mul H'
  exact hF.stronglyMeasurable.integral_prod_right.measurable.const_mul _

theorem otherEdgeKernel_uniform (α N:ℝ)(hN:0<N):
    ∃B≥0,∀t x,‖otherEdgeKernel α N t x‖≤B:=by
  have hχS:HasCompactSupport (fun η:ℝ=>otherEdgeWide (2*Real.pi*η/N)):=otherEdgeWide_scaled_compact hN
  let B:=∫η,‖otherEdgeWide (2*Real.pi*η/N)‖
  have hB:0≤B:=integral_nonneg fun _=>norm_nonneg _
  refine ⟨B,hB,?_⟩
  intro t x
  rw[otherEdgeKernel_fourier _ _ _ _ hN]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  unfold B
  apply integral_congr_ae
  exact ae_of_all _ fun η=>by dsimp only;rw[norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem otherEdgeAdj_integrand_integrable (α N:ℝ)(hN:0<N)(T:ℝ→ℝ)(hT:Measurable T)(g:ℝ→ℂ)(hg:Measurable g)(hI:Integrable g)(x:ℝ):
    Integrable (fun y=>otherEdgeKernel α N (-T y) (x-y)*g y):=by
  obtain ⟨B,hB,hBd⟩:=otherEdgeKernel_uniform α N hN
  apply hI.bdd_mul (c:=B)
  · exact ((otherEdgeKernel_measurable α N).comp (hT.neg.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable
  · exact ae_of_all _ fun y=>hBd (-T y) (x-y)

theorem otherEdgeAdj_ae (α N:ℝ)(T:ℝ→ℝ){g h:ℝ→ℂ}(hEq:g=ᵐ[volume]h)(x:ℝ):
    otherEdgeAdj α N T g x=otherEdgeAdj α N T h x:=by
  unfold otherEdgeAdj
  apply integral_congr_ae
  filter_upwards[hEq] with y hy
  rw[hy]

theorem otherEdgeAdj_add_levels (α N:ℝ)(hN:0<N)(T:ℝ→ℝ)(hT:Measurable T)(h:ℝ→ℂ)(hh:Measurable h)(hI:Integrable h)(K:Finset ℤ)(x:ℝ):
    otherEdgeAdj α N T (otherEdgeLevelTruncation h K) x=
      ∑k∈K,((2:ℝ)^(k:ℝ):ℝ)•otherEdgeAdj α N T (otherEdgeLevelPiece h k) x:=by
  unfold otherEdgeAdj
  simp_rw[otherEdgeLevelTruncation,Finset.mul_sum,Complex.real_smul]
  rw[integral_finsetSum _]
  · apply Finset.sum_congr rfl
    intro k hk
    rw[←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by dsimp only;ring
  · intro k hk
    convert (otherEdgeAdj_integrand_integrable α N hN T hT _ (otherEdgeLevelPiece_measurable hh k) (otherEdgeLevelPiece_integrable hh hI k) x).const_mul (((2:ℝ)^(k:ℝ):ℝ):ℂ) using 1
    funext y
    ring

theorem otherEdgeLevelTruncation_eq (h:ℝ→ℂ)(K:Finset ℤ)(x:ℝ):
    otherEdgeLevelTruncation h K x=(⋃ k∈K,otherEdgeLevel h k).indicator h x:=by
  unfold otherEdgeLevelTruncation
  simp_rw[otherEdgeLevelPiece_exact]
  by_cases H:x∈⋃k∈K,otherEdgeLevel h k
  · obtain ⟨k,hk,hx⟩:=mem_iUnion₂.mp H
    rw[indicator_of_mem H,Finset.sum_eq_single k]
    · rw[indicator_of_mem hx]
    · intro b hb hbne
      rw[indicator_of_notMem]
      intro hx'
      exact Set.disjoint_left.mp (otherEdgeLevel_disjoint h K hb hk hbne) hx' hx
    · exact fun hn=>(hn hk).elim
  · rw[indicator_of_notMem H]
    apply Finset.sum_eq_zero
    intro k hk
    rw[indicator_of_notMem (fun hx=>H (mem_iUnion₂.mpr ⟨k,hk,hx⟩))]

theorem otherEdgeLevelTruncation_norm (h:ℝ→ℂ)(K:Finset ℤ)(x:ℝ):‖otherEdgeLevelTruncation h K x‖≤‖h x‖:=by
  rw[otherEdgeLevelTruncation_eq]
  by_cases H:x∈⋃k∈K,otherEdgeLevel h k <;> simp[H]

theorem otherEdgeAdj_truncated_limit (α N:ℝ)(hN:0<N)(T:ℝ→ℝ)(hT:Measurable T)(h:ℝ→ℂ)(hh:Measurable h)(hI:Integrable h)(x:ℝ)
    (K:ℕ→Finset ℤ)(hK:∀k,volume (otherEdgeLevel h k)≠0→∀ᶠ n in atTop,k∈K n):
    Tendsto (fun n=>otherEdgeAdj α N T (otherEdgeLevelTruncation h (K n)) x) atTop (𝓝 (otherEdgeAdj α N T h x)):=by
  obtain ⟨B,hB,hBd⟩:=otherEdgeKernel_uniform α N hN
  unfold otherEdgeAdj
  apply tendsto_integral_of_dominated_convergence (fun y=>B*‖h y‖)
  · intro n
    have hH:Measurable (otherEdgeLevelTruncation h (K n)):=by
      rw[show otherEdgeLevelTruncation h (K n)=(⋃k∈K n,otherEdgeLevel h k).indicator h from funext (otherEdgeLevelTruncation_eq h (K n))]
      exact hh.indicator (MeasurableSet.biUnion (K n).countable_toSet (fun k _=>otherEdgeLevel_measurable hh k))
    exact (((otherEdgeKernel_measurable α N).comp (hT.neg.prodMk (measurable_const.sub measurable_id))).mul hH).aestronglyMeasurable
  · exact hI.norm.const_mul B
  · exact fun n=>ae_of_all _ fun y=>by rw[norm_mul];exact mul_le_mul (hBd _ _) (otherEdgeLevelTruncation_norm h _ _) (norm_nonneg _) hB
  · have hNull:∀ᵐ y∂volume,∀k:ℤ,volume (otherEdgeLevel h k)=0→y∉otherEdgeLevel h k:=by
      rw[ae_all_iff]
      intro k
      by_cases hz:volume (otherEdgeLevel h k)=0
      · filter_upwards[show ∀ᵐ y∂volume,y∉otherEdgeLevel h k from ae_iff.mpr (by simpa using hz)] with y hy
        exact fun _=>hy
      · exact ae_of_all _ fun y hy=>False.elim (hz hy)
    filter_upwards[hNull] with y hy
    by_cases h0:h y=0
    · have H:∀n,otherEdgeLevelTruncation h (K n) y=0:=by
        intro n;rw[otherEdgeLevelTruncation_eq];by_cases h:y∈⋃k∈K n,otherEdgeLevel h k <;> simp[h,h0]
      simp_rw[H,h0,mul_zero]
      exact tendsto_const_nhds
    let k:=otherEdge_massIndex ‖h y‖
    have hky:y∈otherEdgeLevel h k:=by
      have ht:0<‖h y‖:=norm_pos_iff.mpr h0
      have H:=otherEdge_massIndex_bounds ht
      refine ⟨H.1,?_⟩
      -- strict upper inequality follows directly from floor logarithm
      let t:=Real.log ‖h y‖/Real.log 2
      have he:(2:ℝ)^t=‖h y‖:=by
        rw[Real.rpow_def_of_pos (by norm_num)];unfold t
        rw[show Real.log 2*(Real.log ‖h y‖/Real.log 2)=Real.log ‖h y‖ by field_simp[(Real.log_pos (by norm_num:1<(2:ℝ))).ne'],Real.exp_log ht]
      rw[←he]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      unfold k otherEdge_massIndex
      push_cast
      exact Int.lt_floor_add_one t
    have HK:=hK k (fun hz=>hy k hz hky)
    have HEvent:(fun n=>otherEdgeKernel α N (-T y) (x-y)*otherEdgeLevelTruncation h (K n) y)=ᶠ[atTop]
        fun _=>otherEdgeKernel α N (-T y) (x-y)*h y:=by
      filter_upwards[HK] with n hn
      rw[otherEdgeLevelTruncation_eq,indicator_of_mem (mem_iUnion₂.mpr ⟨k,hn,hky⟩)]
    exact tendsto_const_nhds.congr' HEvent.symm
end
end R532
