module
public import Gap.Recovery.ActualPhaseP31IntegratedSource
public import Gap.Recovery.ActualPhaseP31BorelTensorL2
public import Gap.Core.RankOne.Measurable

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer RankOne
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {Ω V U:Type*}[MeasurableSpace Ω] {μ:Measure Ω}[SFinite μ]
  [NormedAddCommGroup V][NormedSpace ℝ V][CompleteSpace V]
  [NormedAddCommGroup U][NormedSpace ℝ U][CompleteSpace U]
  {ν:Measure ℝ}[SFinite ν]

/-- L² time-fibre domination, with an integrable squared majorant.
The individual slice laws are actual inequalities, not a bound on
replacing the physical field. -/
theorem P31_prod_memLp_of_slice
    {F:Ω×ℝ→V}{G:Ω×ℝ→U}
    (hF:AEStronglyMeasurable F (μ.prod ν))
    (hG:MemLp G 2 (μ.prod ν))
    (hSlices:∀ᵐt∂ν,MemLp (fun x=>F (x,t)) 2 μ∧
      (∫x,‖F (x,t)‖^2∂μ)≤∫x,‖G (x,t)‖^2∂μ):
    MemLp F 2 (μ.prod ν):=by
  apply (memLp_two_iff_integrable_sq_norm hF).mpr
  have hGi:=hG.integrable_norm_pow (p:=2) (by norm_num)
  apply (integrable_prod_iff' (hF.norm.pow 2)).mpr
  refine ⟨hSlices.mono fun t ht=>ht.1.integrable_norm_pow (p:=2) (by norm_num),?_⟩
  have hInt:=hGi.integral_prod_right
  apply hInt.mono' ((hF.norm.pow 2).norm.prod_swap.integral_prod_right') ?_
  filter_upwards [hSlices] with t ht
  change ‖∫ x,‖‖F (x,t)‖^2‖∂μ‖≤∫ x,‖G (x,t)‖^2∂μ
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  rw [Real.norm_of_nonneg (integral_nonneg fun _=>sq_nonneg _)]
  exact ht.2

theorem P31_finite_memLp_integral [IsFiniteMeasure ν] (F:Ω×ℝ→V)
    (hF:MemLp F 2 (μ.prod ν)) :
    MemLp (fun x=>∫t,F (x,t)∂ν) 2 μ :=by
  let L:=(ν univ).toReal
  have hO:∀ᵐx∂μ,ν {t:ℝ|(x,t)∈(univ:Set (Ω×ℝ))}≤ENNReal.ofReal L:=by
    exact ae_of_all _ fun x=>by simp [L,ENNReal.ofReal_toReal (measure_ne_top ν univ)]
  exact (overlap_integral_memLp μ ν F hF univ MeasurableSet.univ ENNReal.toReal_nonneg hO
    (ae_of_all _ fun z hz=>False.elim (hz trivial))).1

theorem P31_finite_integrable_inner_pair
    {F:Ω×ℝ→V} (hF:MemLp F 2 (μ.prod ν))
    [InnerProductSpace ℝ V] [IsFiniteMeasure ν]
    {z:Ω→V}(hz:MemLp z 2 μ):
    Integrable (fun q=>⟪z q.1,F q⟫_ℝ) (μ.prod ν):=by
  have hz':MemLp (fun q:Ω×ℝ=>z q.1) 2 (μ.prod ν):=hz.comp_fst ν
  refine (L2.integrable_inner (𝕜:=ℝ) (hz'.toLp _) (hF.toLp _)).congr ?_
  filter_upwards [hz'.coeFn_toLp,hF.coeFn_toLp] with q hq hq'
  rw [hq,hq']

end YauGap.Recovery
