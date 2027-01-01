module

public import Gap.Recovery.Section10.ActualWeakSphericalPhasePairing

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

set_option maxHeartbeats 1000000 in
theorem actual_movement_real_pair {n:ℕ}(hn:0<n){l:ℝ}(hl:0<l)
    (μ:Measure (Amb n))[IsFiniteMeasure μ](hμ:∀ᵐy∂μ,‖y‖=Real.sqrt n)
    {m:Amb n→ℝ}(hm:Measurable m)(hmB:∀y,m y∈Icc (0:ℝ) 1):
    ENNReal.ofReal (∫y,∫x,kernel n l x y*(m x-m y)^2∂round n∂μ)=
    (∫⁻y,∫⁻x,ENNReal.ofReal (kernel n l y x*(m x-m y)^2)∂round n∂μ):=by
  have hPairM:Measurable (fun q:Amb n×Amb n=> (m q.2-m q.1)^2):=
    ((hm.comp measurable_snd).sub (hm.comp measurable_fst)).pow_const _
  have hPairB:∀q:Amb n×Amb n,|(m q.2-m q.1)^2|≤1:=by
    intro q
    rw [abs_of_nonneg (sq_nonneg _)]
    have hdiff:|m q.2-m q.1|≤1:=abs_le.mpr ⟨by linarith [(hmB q.2).1,(hmB q.1).2],by linarith [(hmB q.2).2,(hmB q.1).1]⟩
    rw [←sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hdiff
  have hInt:=integrable_actual_heat_bdd_multiplier hn hl μ (round n)
    hμ (round_support n) hPairM hPairB
  have hJ:Measurable (fun q:Amb n×Amb n=>ENNReal.ofReal (kernel n l q.1 q.2*(m q.2-m q.1)^2)):=
    (((kernel_smooth hn hl).continuous.measurable).mul hPairM).ennreal_ofReal
  have hNon:∀ᵐq∂μ.prod (round n),0≤kernel n l q.1 q.2*(m q.2-m q.1)^2:=by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=round n)).ae hμ,
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=round n)).ae (round_support n)] with q hy hx
    exact mul_nonneg (kernel_positive hn hl hy hx).le (sq_nonneg _)
  have hReal:(∫y,∫x,kernel n l x y*(m x-m y)^2∂round n∂μ)=
    (∫y,∫x,kernel n l y x*(m x-m y)^2∂round n∂μ):=by
    apply integral_congr_ae;filter_upwards with y
    apply integral_congr_ae;filter_upwards with x
    rw [kernel_symm l x y]
  rw [hReal,←integral_prod _ hInt,ofReal_integral_eq_lintegral_ofReal hInt hNon,lintegral_prod _ hJ.aemeasurable]

end YauGap.Recovery
