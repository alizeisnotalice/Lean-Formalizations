module
public import Gap.Recovery.ActualPhaseAnnularGraph
public import Gap.Recovery.ActualPhaseLocalizedYoung
public import Gap.Recovery.ActualPhaseM38SelfPair
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 3000000

theorem phase_stress_pair_integrable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}
    (pair:SmoothPair ρ A){d v:Amb n→Amb n}(hd:MemLp d 2 (weighted ρ))(hv:MemLp v 2 (weighted ρ)):
    Integrable (fun x=>⟪A x (d x),v x⟫_ℝ) (weighted ρ):=by
  let τ:=weighted ρ
  let F x:=⟪A x (d x),v x⟫_ℝ
  have hApply:Continuous (fun z:End n×Amb n=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
  have hA:AEStronglyMeasurable A τ:=pair.2.1.continuous.aestronglyMeasurable
  have hMeas:AEStronglyMeasurable F τ:=(hApply.comp_aestronglyMeasurable (hA.prodMk hd.aestronglyMeasurable)).inner hv.aestronglyMeasurable
  exact (hd.norm.integrable_mul hv.norm).mono' hMeas (by
    filter_upwards [pair.2.2.1.2.2.2.1] with x hx
    have hU:=Smoothing.admissible_norm_le hx
    change |F x|≤‖d x‖*‖v x‖
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hU (norm_nonneg (d x)))) (norm_nonneg _)))

/-- Actual weak physical pairing on the same round graph is additive
in the second graph variable, also for nonsmooth H¹ test fields. -/
theorem phase_graph_stress_pair_add {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}
    (pair:SmoothPair ρ A)(p:RoundDensityBounds ρ){d:Amb n→Amb n}(hd:MemLp d 2 (weighted ρ))
    (U W:RoundDomain n):
    (∫x,⟪A x (d x),roundH2Gradient (U+W) x⟫_ℝ∂weighted ρ)=
      (∫x,⟪A x (d x),roundH2Gradient U x⟫_ℝ∂weighted ρ)+
      ∫x,⟪A x (d x),roundH2Gradient W x⟫_ℝ∂weighted ρ:=by
  have hU:MemLp (roundH2Gradient U:Amb n→Amb n) 2 (weighted ρ):=((Lp.memLp (roundH2Gradient U)).smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
  have hW:MemLp (roundH2Gradient W:Amb n→Amb n) 2 (weighted ρ):=((Lp.memLp (roundH2Gradient W)).smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
  rw [←integral_add (phase_stress_pair_integrable pair hd hU) (phase_stress_pair_integrable pair hd hW)]
  apply integral_congr_ae
  have he:=Lp.coeFn_add (roundH2Gradient U) (roundH2Gradient W)
  filter_upwards [(Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le he] with x hx
  rw [map_add,hx,Pi.add_apply,inner_add_right]

theorem phase_graph_stress_pair_sub {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}
    (pair:SmoothPair ρ A)(p:RoundDensityBounds ρ){d:Amb n→Amb n}(hd:MemLp d 2 (weighted ρ))
    (U W:RoundDomain n):
    (∫x,⟪A x (d x),roundH2Gradient (U-W) x⟫_ℝ∂weighted ρ)=
      (∫x,⟪A x (d x),roundH2Gradient U x⟫_ℝ∂weighted ρ)-
      ∫x,⟪A x (d x),roundH2Gradient W x⟫_ℝ∂weighted ρ:=by
  have h:=phase_graph_stress_pair_add pair p hd (U-W) W
  rw [sub_add_cancel] at h
  linarith only [h]

theorem phase_graph_twoTime_self_pair {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}
    (pair:SmoothPair ρ A)(p:RoundDensityBounds ρ)(hn:0<n){l s:ℝ}(hl:0<l)
    {H:Amb n→ℝ}{d:Amb n→Amb n}(hH:MemLp (ρ*H) 2 (round n))(hd:MemLp d 2 (weighted ρ))
    {B₁ B₂:ℝ}
    (h₁:2*|∫x,⟪A x (d x),roundH2Gradient (s⁻¹ • roundPrimitiveGraphMap hn hl.le (hH.toLp (ρ*H))) x⟫_ℝ∂weighted ρ|≤B₁)
    (h₂:2*|∫x,⟪A x (d x),roundH2Gradient (s⁻¹ • roundPrimitiveGraphMap hn (half_pos hl).le (hH.toLp (ρ*H))) x⟫_ℝ∂weighted ρ|≤B₂):
    2*|∫x,⟪A x (d x),roundH2Gradient (phaseAnnularGraphMap hn hl s (hH.toLp (ρ*H))) x⟫_ℝ∂weighted ρ|≤B₁+B₂:=by
  have he:phaseAnnularGraphMap hn hl s (hH.toLp (ρ*H))=
     s⁻¹ • roundPrimitiveGraphMap hn hl.le (hH.toLp (ρ*H))-
     s⁻¹ • roundPrimitiveGraphMap hn (half_pos hl).le (hH.toLp (ρ*H)):=by
    change s⁻¹ • (roundPrimitiveGraphMap hn hl.le (hH.toLp (ρ*H))-roundPrimitiveGraphMap hn (half_pos hl).le (hH.toLp (ρ*H)))=_
    rw [smul_sub]
  rw [he,phase_graph_stress_pair_sub pair p hd]
  let a:=∫x,⟪A x (d x),roundH2Gradient (s⁻¹ • roundPrimitiveGraphMap hn hl.le (hH.toLp (ρ*H))) x⟫_ℝ∂weighted ρ
  let b:=∫x,⟪A x (d x),roundH2Gradient (s⁻¹ • roundPrimitiveGraphMap hn (half_pos hl).le (hH.toLp (ρ*H))) x⟫_ℝ∂weighted ρ
  have htri:|a-b|≤|a|+|b|:=by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le a 0 b
  change 2*|a-b|≤_
  exact (mul_le_mul_of_nonneg_left htri (by norm_num)).trans (by linarith only [h₁,h₂])

/-- Exact source subtraction H=g+q followed by the actual localized
weighted Young estimate. The residual trace remains a weighted
physical energy, not an ambient gradient. -/
theorem phase_annularPair_source_change {n:ℕ}{ρ V:Amb n→ℝ}{A:Amb n→End n}
    (pair:SmoothPair ρ A)(p:RoundDensityBounds ρ)(hn:0<n){l s:ℝ}(hl:0<l)
    {H g q:Amb n→ℝ}{dH:Amb n→Amb n}
    (hH:MemLp (ρ*H) 2 (round n))(hg:MemLp (ρ*g) 2 (round n))(hq:MemLp (ρ*q) 2 (round n))
    (hd:MemLp dH 2 (weighted ρ))(he:H=ᵐ[round n] g+q)
    (hVm:Measurable V)(hVB:∀ᵐx∂weighted ρ,V x∈Icc (0:ℝ) 2)
    (hS:∀ᵐx∂weighted ρ,dH x≠0→1/9≤V x)
    {ε B₀ Bq:ℝ}(hε:0<ε)
    (hB:2*|∫x,⟪A x (dH x),roundH2Gradient (phaseAnnularGraphMap hn hl s (hH.toLp (ρ*H))) x⟫_ℝ∂weighted ρ|≤B₀)
    (hBq:(∫x,V x*⟪A x (roundH2Gradient (phaseAnnularGraphMap hn hl s (hq.toLp (ρ*q))) x),
      roundH2Gradient (phaseAnnularGraphMap hn hl s (hq.toLp (ρ*q))) x⟫_ℝ∂weighted ρ)≤Bq):
    2*|∫x,⟪A x (dH x),roundH2Gradient (phaseAnnularGraphMap hn hl s (hg.toLp (ρ*g))) x⟫_ℝ∂weighted ρ|≤
      B₀+ε*(∫x,⟪A x (dH x),dH x⟫_ℝ∂weighted ρ)+(9/ε)*Bq:=by
  let UH:=phaseAnnularGraphMap hn hl s (hH.toLp (ρ*H))
  let Ug:=phaseAnnularGraphMap hn hl s (hg.toLp (ρ*g))
  let Uq:=phaseAnnularGraphMap hn hl s (hq.toLp (ρ*q))
  let z:Amb n→Amb n:=roundH2Gradient Uq
  have hz:MemLp z 2 (weighted ρ):=((Lp.memLp (roundH2Gradient Uq)).smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
  have heU:UH=Ug+Uq:=phaseAnnularGraph_sum hn hl s hH hg hq he
  have heq:Ug=UH-Uq:=eq_sub_of_add_eq heU.symm
  change 2*|∫x,⟪A x (dH x),roundH2Gradient Ug x⟫_ℝ∂weighted ρ|≤_
  rw [heq,phase_graph_stress_pair_sub pair p hd]
  let a:=∫x,⟪A x (dH x),roundH2Gradient UH x⟫_ℝ∂weighted ρ
  let b:=∫x,⟪A x (dH x),roundH2Gradient Uq x⟫_ℝ∂weighted ρ
  have hy:=phase_localized_stress_pair_young pair hd hz hVm hVB hS hε
  have hbb:2*|b|≤ε*(∫x,⟪A x (dH x),dH x⟫_ℝ∂weighted ρ)+(9/ε)*Bq:=
    hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBq (by positivity)))
  have htri:|a-b|≤|a|+|b|:=by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le a 0 b
  change 2*|a-b|≤_
  exact (mul_le_mul_of_nonneg_left htri (by norm_num)).trans (by linarith only [hB,hbb])
end YauGap.Recovery
