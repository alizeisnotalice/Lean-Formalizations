module
public import Gap.Recovery.ActualPhaseP31AccumulatedBounds
public import Gap.Recovery.ActualPhaseP31ProjectionReadout
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

theorem P31_lintegral_late_eq {F:ℝ→ℝ≥0∞}{a:ℝ}
    (hZ:∀ᵐt∂logTime T,t≤a→F t=0):
    (∫⁻t,F t∂logTime T)=∫⁻t,F t∂(logTime T).restrict (Ioi a):=by
  rw [←lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  filter_upwards [hZ] with t ht
  by_cases he:t∈Ioi a
  · rw [indicator_of_mem he]
  · rw [indicator_of_notMem he,ht (le_of_not_gt he)]

set_option maxHeartbeats 2700000 in
theorem actual_P31_accumulated_projected_readout
    (W:ActualP31CommonJet B f)(W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
    {h:ℝ}(hh:0<h){a:ℝ}(ha:0<a)
    (hCut:∀t∈Ioc 0 T,t≤a→∀x,‖x‖=Real.sqrt n→x∉centralBand c C s X.scale t)
    {d:Amb n→Amb n}(hd:MemLp d 2 (round n)):
    let ν:=(logTime T).restrict (Ioi a)
    let P x:=∫t,P31rotatedStress W h t x∂ν
    (∫⁻t,∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A (W₀*commonScaleFactor X (f^2) t) x (d x))∂round n∂logTime T)=
      ENNReal.ofReal (∫x,⟪P x (d x),d x⟫_ℝ∂round n):=by
  intro ν P
  let μ:=round n
  let _ : IsFiniteMeasure ν:=actual_P31_late_logtime_finite B.hT ha
  let E(t:ℝ)(x:Amb n):=⟪P31rotatedStress W h t x (d x),d x⟫_ℝ
  have hMe:=actual_P31_rotated_fields_measurable W h
  obtain ⟨M,hM,hBound⟩:=actual_P31_rotated_fields_late_bound W hh ha
  have hPL:MemLp (fun z:Amb n×ℝ=>P31rotatedStress W h z.2 z.1) 2 (μ.prod ν):=
    MemLp.of_bound (hMe.2.2.1.comp measurable_swap).aestronglyMeasurable M (hBound.mono fun _ hx=>hx.2.2)
  have hdL:MemLp (fun z:Amb n×ℝ=>d z.1) 2 (μ.prod ν):=hd.comp_fst ν
  have hE:Integrable (fun z:Amb n×ℝ=>E z.2 z.1) (μ.prod ν):=by
    have hm:AEStronglyMeasurable (fun z:Amb n×ℝ=>E z.2 z.1) (μ.prod ν):=
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hPL.aestronglyMeasurable.prodMk hdL.aestronglyMeasurable)).inner hdL.aestronglyMeasurable
    refine ((hdL.integrable_norm_pow (p:=2) (by norm_num)).const_mul M).mono' hm ?_
    filter_upwards [hBound] with z hz
    change ‖⟪P31rotatedStress W h z.2 z.1 (d z.1),d z.1⟫_ℝ‖≤M*‖d z.1‖^2
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (((mul_le_mul_of_nonneg_right
      (((P31rotatedStress W h z.2 z.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz.2.2 (norm_nonneg _))) (norm_nonneg _))).trans_eq (by ring))
  have he(t:ℝ)(ht:t∈Ioc 0 T):W.val t=ᵐ[μ]W₀*commonScaleFactor X (f^2) t:=by
    apply Measure.absolutelyContinuous_of_le_smul p.le_weighted
    filter_upwards [W.val_eq t ht,hW] with x hx hy
    rw [hx]
    change X.weight x*(f (X.scale t x/s))^2=W₀ x*(f (X.scale t x/s))^2
    rw [hy]
  have hN:∀t∈Ioc 0 T,∀ᵐx∂μ,0≤E t x:=fun t ht=>
    (actual_directionCost_integrable hn (mul_pos hh ht.1) pair (Measurable.of_uncurry_left W.measurable_val)
      (W.weak t ht).1 (ae_of_all _ fun x=>(W.bounded t x).1) hd).2
  have hZ:∀ᵐt∂logTime T,t≤a→(∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A
      (W₀*commonScaleFactor X (f^2) t) x (d x))∂μ)=0:=by
    filter_upwards [ae_time T] with t ht hta
    rw [←lintegral_zero (μ:=μ)]
    apply lintegral_congr_ae
    filter_upwards [actual_directionCost_congr (ρ:=ρ) (A:=A) hn (h*t) (he t ht),actual_P31_rotated_fields_early_zero W (h:=h) hCut ht hta] with x hx hz
    rw [←hx]
    change ENNReal.ofReal (E t x)=0
    unfold E
    rw [hz.2.2.1]
    simp
  rw [P31_lintegral_late_eq hZ]
  have hRow:∀ᵐt∂ν,(∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A
      (W₀*commonScaleFactor X (f^2) t) x (d x))∂μ)=ENNReal.ofReal (∫x,E t x∂μ):=by
    filter_upwards [ae_restrict_of_ae (ae_time T),hE.prod_left_ae] with t ht hEi
    rw [ofReal_integral_eq_lintegral_ofReal hEi (hN t ht)]
    apply lintegral_congr_ae
    filter_upwards [actual_directionCost_congr (ρ:=ρ) (A:=A) hn (h*t) (he t ht)] with x hx
    rw [←hx]
    rfl
  rw [lintegral_congr_ae hRow,←ofReal_integral_eq_lintegral_ofReal hE.integral_prod_right
    (by filter_upwards [ae_restrict_of_ae (ae_time T)] with t ht;exact integral_nonneg_of_ae (hN t ht))]
  congr 1
  rw [←integral_prod_symm _ hE,integral_prod _ hE]
  apply integral_congr_ae
  filter_upwards [(hPL.integrable (by norm_num)).prod_right_ae] with x hx
  let C:End n→L[ℝ]ℝ:=(innerSL ℝ (d x)).comp (ContinuousLinearMap.apply ℝ (Amb n) (d x))
  have heq:(∫t,E t x∂ν)=∫t,C (P31rotatedStress W h t x)∂ν:=by
    apply integral_congr_ae
    exact ae_of_all _ fun t=>real_inner_comm _ _
  rw [heq,C.integral_comp_comm hx]
  change ⟪d x,P x (d x)⟫_ℝ=⟪P x (d x),d x⟫_ℝ
  exact real_inner_comm _ _
end YauGap.Recovery
