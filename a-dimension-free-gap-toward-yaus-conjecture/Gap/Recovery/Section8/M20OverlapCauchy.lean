module
public import Gap.Recovery.DetectorLocalCosts
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set
open scoped ENNReal
set_option maxHeartbeats 2000000 in
theorem M20_overlap_cauchy {X:Type*}[MeasurableSpace X](σ:Measure X)[SFinite σ]
    (μ:Measure ℝ)[SFinite μ](E:X→Set ℝ)(hE:∀x,MeasurableSet (E x))
    (f:ℝ→X→ℝ)(hfm:Measurable (fun q:ℝ×X=> (E q.2).indicator (fun t=>f t q.2) q.1))
    {K:ℝ}(hK:0≤K)(hOcc:∀ᵐx∂σ,μ (E x)≤ENNReal.ofReal K)
    (hQ:(∫⁻t,∫⁻x,ENNReal.ofReal (((E x).indicator (fun t=>f t x) t)^2)∂σ∂μ)≠⊤):
    (∫⁻x,ENNReal.ofReal ((∫t in E x,f t x∂μ)^2)∂σ)≤
      ENNReal.ofReal K*(∫⁻t,∫⁻x,ENNReal.ofReal (((E x).indicator (fun t=>f t x) t)^2)∂σ∂μ):=by
  let F(t:ℝ)(x:X):=(E x).indicator (fun t=>f t x) t
  let H(t:ℝ)(x:X):=ENNReal.ofReal ((F t x)^2)
  have hHm:Measurable (Function.uncurry H):=(hfm.pow_const 2).ennreal_ofReal
  have hSwap:(∫⁻t,∫⁻x,H t x∂σ∂μ)=∫⁻x,∫⁻t,H t x∂μ∂σ:=lintegral_lintegral_swap hHm.aemeasurable
  have hFin:∀ᵐx∂σ, (∫⁻t,H t x∂μ)<⊤:=(ae_lt_top (hHm.comp measurable_swap).lintegral_prod_right' (hSwap ▸ hQ))
  rw [hSwap,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hOcc,hFin] with x hx hfin
  let ν:=μ.restrict (E x)
  let _ : IsFiniteMeasure ν:=⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact hx.trans_lt ENNReal.ofReal_lt_top⟩
  have hMeas:AEStronglyMeasurable (fun t=>f t x) ν:=by
    have hMasked:Measurable (fun t=>F t x):=hfm.comp (measurable_id.prodMk measurable_const)
    apply hMasked.aestronglyMeasurable.restrict.congr
    filter_upwards [ae_restrict_mem (hE x)] with t ht
    exact indicator_of_mem ht (fun t=>f t x)
  have hInt:(∫⁻t,ENNReal.ofReal ((f t x)^2)∂ν)=∫⁻t,H t x∂μ:=by
    rw [←lintegral_indicator (hE x)]
    apply lintegral_congr
    intro t
    by_cases ht:t∈E x <;> simp [H,F,ht]
  have hL:MemLp (fun t=>f t x) 2 ν:=by
    apply (memLp_two_iff_integrable_sq hMeas).mpr
    apply (lintegral_ofReal_ne_top_iff_integrable (hMeas.pow 2) (ae_of_all _ fun _=>sq_nonneg _)).mp
    change (∫⁻t,ENNReal.ofReal ((f t x)^2)∂ν)≠⊤
    rw [hInt]
    exact hfin.ne
  have hCS:=integral_abs_le_sqrt_measure_mul_sqrt_sq ν hL
  have hAbs:|∫t,f t x∂ν|≤∫t,|f t x|∂ν:=by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun t=>f t x) (μ:=ν))
  have hBound:((∫t,f t x∂ν)^2)≤ν.real univ*(∫t,(f t x)^2∂ν):=by
    have h:=pow_le_pow_left₀ (abs_nonneg _) (hAbs.trans hCS) 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)] at h
    exact h
  have hM:ν.real univ≤K:=by
    unfold Measure.real ν
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (ENNReal.toReal_le_toReal ((hx.trans_lt ENNReal.ofReal_lt_top).ne) ENNReal.ofReal_ne_top).2 hx |>.trans_eq (ENNReal.toReal_ofReal hK)
  have hB:=hBound.trans (mul_le_mul_of_nonneg_right hM (integral_nonneg fun _=>sq_nonneg _))
  refine (ENNReal.ofReal_le_ofReal hB).trans_eq ?_
  rw [ENNReal.ofReal_mul hK,ofReal_integral_eq_lintegral_ofReal (hL.integrable_sq) (ae_of_all _ fun _=>sq_nonneg _),hInt]
end YauGap.Recovery
