module

public import Gap.Recovery.Section10.ActualRetainedPhaseScoreSource

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Metric
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct

namespace RecoveryRetainedSelection
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

set_option maxHeartbeats 1000000 in
theorem sec10ScoreWeight_measurable (i:ℕ)(t:ℝ):Measurable (P.sec10ScoreWeight i t):=by
  unfold sec10ScoreWeight
  apply Measurable.indicator _ (Transport.band_measurable (P.Q i) (r.scale_pos k).le (1/8) 16 t)
  unfold CommonPhysicalSources.weight commonWeight
  exact Finset.measurable_sum _ fun zz hi=>((continuous_posPow 4).measurable.comp
    ((Lp.stronglyMeasurable (weightedH2Value (p k) ((P.Q i).component zz).u)).measurable.sub measurable_const)).const_mul _

/-- Actual pointwise projected-score M19 integrand, uniform in the
phase and with exactly the original ψ-angle and central band weight.
The second factor is the one bounded by M12 after time integration. -/
theorem sec10_phase_point_score (hj:j∈Finset.Icc 2 J)(hK:0<K)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ){ℓ:ℝ}(hℓ:0<ℓ)
    {x:Amb (I k).dim}(hx:‖x‖=Real.sqrt (I k).dim)
    {e:Amb (I k).dim ⊗[ℝ] Amb (I k).dim}(he:‖e‖=1)
    {z:Amb (I k).dim→ℝ}(hz:Measurable z)(hzB:∀y,|z y|≤1):
    let n:=(I k).dim
    let A:=(I k).A
    let τ:=weighted (I k).ρ
    let g:=fun y=>activatedFactor K (P.ctx i t y)*z y
    let W:=P.sec10ScoreWeight i t
    let a:=c j*(1/4:ℝ)^4
    ‖lineComplement e (normalScoreVector n τ A g ℓ x)‖^2≤
      a⁻¹*(∫ y,kernel n ℓ x y*P.sec10Psi i t y*projectedLineGap n A e y∂τ)*
      (∫ y,normalScoreEnergy n A x ℓ y*W y∂τ):=by
  intro n A τ g W a
  let pair:SmoothPair (I k).ρ A:=(I k).pair
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have ha:0<a:=mul_pos (hc j) (by norm_num)
  have hw:= (P.Q i).weight_bounded (r.scale_pos k).le
  have hm:Measurable W:=P.sec10ScoreWeight_measurable i t
  have hW₀:∀y,0≤W y:=by
    intro y
    change 0≤(centralBand (1/8) 16 (r.s k) (P.Q i).scale t).indicator (P.Q i).weight y
    by_cases hy:y∈centralBand (1/8) 16 (r.s k) (P.Q i).scale t
    · rw [Set.indicator_of_mem hy];exact hw.1 y
    · rw [Set.indicator_of_notMem hy]
  have hWB:∀ᵐ y∂τ,‖W y‖≤∑zz∈(P.Q i).indices,(P.Q i).c zz*((P.Q i).component zz).M^4:=by
    filter_upwards [hw.2.2] with y hy
    rw [Real.norm_of_nonneg (hW₀ y)]
    change _≤_
    have hLe:W y≤(P.Q i).weight y:=by
      change (centralBand (1/8) 16 (r.s k) (P.Q i).scale t).indicator (P.Q i).weight y≤(P.Q i).weight y
      by_cases hs:y∈centralBand (1/8) 16 (r.s k) (P.Q i).scale t
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs];exact hw.1 y
    exact hLe.trans hy
  have hg:Measurable g:=(((risingCutoff_smooth (1/3) (2/3)).continuous.comp
    (activationWeight_smooth K).continuous).measurable.comp
      (Measurable.of_uncurry_left (P.ctx_measurable i))).mul hz
  have hgB:∀ y,‖g y‖≤1:=by
    intro y
    change |activatedFactor K (P.ctx i t y)*z y|≤1
    rw [abs_mul,abs_of_nonneg (show 0≤activatedFactor K (P.ctx i t y) from risingCutoff_nonneg _ _ _)]
    exact mul_le_one₀ (risingCutoff_le_one _ _ _) (abs_nonneg _) (hzB y)
  have hgi:Integrable g τ:=Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hgB)
  have hScore:= (normalScoreEnergy_integrable hn pair hℓ hx).mul_bdd hm.aestronglyMeasurable hWB
  let J y:=kernel n ℓ x y*projectedLineGap n A e y
  have hJ:Continuous J:=(kernel_slice hn hℓ x).continuous.mul
    (continuous_projectedLineGap pair.2.1.continuous e)
  have hJ₀:∀ᵐy∂τ,0≤J y:=pair.2.2.1.2.1.mono fun y hy=>
    mul_nonneg (kernel_positive hn hℓ hx hy).le
      (projectedLineGap_and_normal_CS hn pair hy he (gradS (kernel n ℓ x) y)).1
  have hRatio:∀ᵐy∂τ,g y^2/W y≤a⁻¹*P.sec10Psi i t y:=
    Eventually.of_forall fun y=>(P.sec10_phase_score_source hj hK i hi t hzB y).2
  have hR₀:∀y,0≤g y^2/W y:=fun y=>div_nonneg (sq_nonneg _) (hW₀ y)
  have hΨB:∀y,P.sec10Psi i t y∈Icc 0 1:=fun y=>activationEnlargement_between K _
  have hRatioB:∀ᵐy∂τ,‖g y^2/W y‖≤a⁻¹:=by
    filter_upwards [hRatio] with y hy
    rw [Real.norm_of_nonneg (hR₀ y)]
    exact hy.trans (mul_le_of_le_one_right (inv_nonneg.mpr ha.le) (hΨB y).2)
  have hAngBase:Integrable J τ:=pair.2.2.1.integrable hJ
  have hAng:=hAngBase.mul_bdd ((hg.pow_const 2).div hm).aestronglyMeasurable hRatioB
  have hAngExact:Integrable (fun y=>kernel n ℓ x y*(g y^2/W y)*projectedLineGap n A e y) τ:=
    hAng.congr (Eventually.of_forall fun y=>by dsimp [J];ring)
  have hΨInt:Integrable (fun y=>kernel n ℓ x y*P.sec10Psi i t y*projectedLineGap n A e y) τ:=
    (hAngBase.mul_bdd (P.sec10Psi_measurable i t).aestronglyMeasurable (c:=1)
      (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hΨB y).1];exact (hΨB y).2)).congr
      (Eventually.of_forall fun y=>by dsimp [J];ring)
  have hFsup:∀ᵐy∂τ,g y≠0→0<W y:=
    Eventually.of_forall fun y=>(P.sec10_phase_score_source hj hK i hi t hzB y).1
  have hBound:=weak_weighted_projected_normalScore hn pair hℓ hx hg hgi hm he
    (Eventually.of_forall hW₀) hFsup hAngExact hScore
  have hA:(∫y,kernel n ℓ x y*(g y^2/W y)*projectedLineGap n A e y∂τ)≤
      a⁻¹*(∫y,kernel n ℓ x y*P.sec10Psi i t y*projectedLineGap n A e y∂τ):=by
    rw [←integral_const_mul]
    apply integral_mono_ae hAngExact (hΨInt.const_mul _)
    filter_upwards [hRatio,hJ₀] with y hy hJp
    calc
      _ = J y*(g y^2/W y):=by dsimp [J];ring
      _ ≤ J y*(a⁻¹*P.sec10Psi i t y):=mul_le_mul_of_nonneg_left hy hJp
      _ = _:=by dsimp [J];ring
  apply hBound.trans (mul_le_mul_of_nonneg_right hA _)
  apply integral_nonneg_of_ae
  filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hAy
  exact mul_nonneg (div_nonneg (complement_pos hn hy hAy _) (kernel_positive hn hℓ hx hy).le) (hW₀ y)

end RecoveryRetainedSelection

end YauGap.Recovery
