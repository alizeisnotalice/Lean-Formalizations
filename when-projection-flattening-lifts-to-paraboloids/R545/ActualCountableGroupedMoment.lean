module
public import R543.ActualGroupedJensen
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

def countablePositiveSum {d:ℕ}{ι:Type*}(c:ι→ℝ)(ν:ι→Measure (EVec d)):Measure (EVec d):=
  Measure.sum (fun i=>ENNReal.ofReal (c i)•ν i)

theorem countablePositiveSum_finite {d:ℕ}{ι:Type*}(c:ι→ℝ)(ν:ι→Measure (EVec d))
    (hc:∀i,0≤c i)(hC:Summable c)(hMass:∀i,ν i univ≤1):
    IsFiniteMeasure (countablePositiveSum c ν):=by
  constructor
  rw[countablePositiveSum,Measure.sum_apply _ MeasurableSet.univ]
  simp only[Measure.smul_apply,smul_eq_mul]
  have h: (∑'i,ENNReal.ofReal (c i)*ν i univ)≤ ∑'i,ENNReal.ofReal (c i):=
    ENNReal.tsum_le_tsum fun i=>mul_le_of_le_one_right bot_le (hMass i)
  rw[←ENNReal.ofReal_tsum_of_nonneg hc hC] at h
  exact h.trans_lt ENNReal.ofReal_lt_top

theorem countablePositiveSum_mass {d:ℕ}{ι:Type*}(c:ι→ℝ)(ν:ι→Measure (EVec d))
    (hc:∀i,0≤c i)(hC:Summable c)(hMass:∀i,ν i univ≤1):
    (countablePositiveSum c ν).real univ≤∑'i,c i:=by
  have h:countablePositiveSum c ν univ≤ENNReal.ofReal (∑'i,c i):=by
    rw[countablePositiveSum,Measure.sum_apply _ MeasurableSet.univ,ENNReal.ofReal_tsum_of_nonneg hc hC]
    simp only[Measure.smul_apply,smul_eq_mul]
    exact ENNReal.tsum_le_tsum fun i=>mul_le_of_le_one_right bot_le (hMass i)
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hc) h

/-- Actual countable positive mixture, obtaining the finite moment
bound by true Bochner convergence of the finite mixture Fourier transforms. -/
theorem actual_countable_grouped_sum_moment {d:ℕ}{ι:Type*}[Countable ι]
    (ω:Measure (EVec d))[IsFiniteMeasure ω]
    (c:ι→ℝ)(ν:ι→Measure (EVec d))[∀i,IsFiniteMeasure (ν i)]
    (hc:∀i,0≤c i)(hC:Summable c)(hMass:∀i,ν i univ≤1)
    {p:ℕ}(hp:0<p){Q L:ℝ}(hQ:0≤Q)(hL:(∑'i,c i)≤L)
    (hMom:∀i,(∫ξ,‖fourierMeasure (ν i) ξ‖^p ∂ω)≤Q):
    (∫ξ,‖fourierMeasure (countablePositiveSum c ν) ξ‖^p ∂ω)≤L^p*Q:=by
  let μ:=countablePositiveSum c ν
  letI:IsFiniteMeasure μ:=countablePositiveSum_finite c ν hc hC hMass
  let μs(s:Finset ι):Measure (EVec d):=groupedPositiveSum s c ν
  have hμs(s:Finset ι):μs s≤μ:=by
    unfold μs groupedPositiveSum μ countablePositiveSum
    apply Measure.le_iff.mpr
    intro A hA
    rw[Measure.finsetSum_apply,Measure.sum_apply _ hA]
    exact ENNReal.sum_le_tsum s
  have hL0:0≤L:=(tsum_nonneg hc).trans hL
  have hBound(s:Finset ι)(ξ:EVec d):‖fourierMeasure (μs s) ξ‖^p≤L^p:=by
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    refine (norm_charFun_le _).trans ?_
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (hμs s univ)).trans
      ((countablePositiveSum_mass c ν hc hC hMass).trans hL)
  have hFinite(s:Finset ι):(∫ξ,‖fourierMeasure (μs s) ξ‖^p ∂ω)≤L^p*Q:=
    actual_grouped_sum_moment ω s c ν (fun i _=>hc i) hp hQ
      ((hC.sum_le_tsum s (fun i _=>hc i)).trans hL) (fun i _=>hMom i)
  have hLim(ξ:EVec d):Tendsto (fun s:Finset ι=>fourierMeasure (μs s) ξ) atTop (𝓝 (fourierMeasure μ ξ)):=by
    let f:EVec d→ℂ:=fun x=>Complex.exp (⟪x,-(2*Real.pi)•ξ⟫*Complex.I)
    have H:=hasSum_integral_measure (μ:=fun i=>ENNReal.ofReal (c i)•ν i)
      (show Integrable f μ from fourierPhase_integrable ξ μ)
    change Tendsto (fun s:Finset ι=>∑i∈s,∫x,f x∂(ENNReal.ofReal (c i)•ν i)) atTop
      (𝓝 (∫x,f x∂μ)) at H
    have he (s:Finset ι):fourierMeasure (μs s) ξ=∑i∈s,∫x,f x∂(ENNReal.ofReal (c i)•ν i):=by
      unfold μs groupedPositiveSum fourierMeasure
      rw[charFun_apply,integral_finsetSum_measure]
      intro i hi
      exact (fourierPhase_integrable ξ (ν i)).smul_measure ENNReal.ofReal_ne_top
    have hfun:(fun s:Finset ι=>fourierMeasure (μs s) ξ)=(fun s=>∑i∈s,∫x,f x∂(ENNReal.ofReal (c i)•ν i)):=funext he
    rw[hfun]
    exact H
  have hT:Tendsto (fun s:Finset ι=>∫ξ,‖fourierMeasure (μs s) ξ‖^p ∂ω) atTop
      (𝓝 (∫ξ,‖fourierMeasure μ ξ‖^p ∂ω)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>L^p)
    · exact Eventually.of_forall fun s=>(fourierMoment_integrable ω (μs s) p).aestronglyMeasurable
    · exact Eventually.of_forall fun s=>Eventually.of_forall fun ξ=>by
        rw[Real.norm_of_nonneg (by positivity)];exact hBound s ξ
    · exact integrable_const _
    · exact Eventually.of_forall fun ξ=>(hLim ξ).norm.pow _
  exact le_of_tendsto hT (Eventually.of_forall hFinite)

end
end R545.Actual
