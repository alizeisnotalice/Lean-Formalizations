module

public import Gap.Geometry.CommonFirstMixedLog
public import Gap.Geometry.CommonCutoffLogBudget
public import Gap.Angular.ActualCommonHighCutoffBorel
public import Gap.Moving.LogSignedAngular

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonSecondMixed (X : CommonPhysicalSources hn p pair s ι)
    (h : ℝ → ℝ) (W : Amb n → ℝ) (t : ℝ) :=
  let τ := weighted ρ
  let χ := sharpHighMovingCutoff s t (X.scale t)
  let G := W*commonProfileMask X h t
  let J := stressHeatPrimitiveGradient τ G t (cutoffTime t)
  ∫ x,⟪(1-χ x) • Transport.commonGradient X x+X.weight x • (-gradS χ x),A x (J x)⟫_ℝ ∂τ

set_option maxHeartbeats 1600000 in
theorem common_second_mixed_borel (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {T : ℝ} (hTU : 2*T ≤ X.U)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight) :
    ∃ G : ℝ → ℝ, Measurable G ∧ ∀ t ∈ Ioc 0 T,G t = commonSecondMixed X h W t := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let Z := fun t => W*commonProfileMask X h t
  have hH : Measurable (Function.uncurry (commonProfileMask X h)) :=
    hh.continuous.measurable.comp (common_primitive_borel X hs).1
  have hZ : Measurable (Function.uncurry Z) := (hW.meas.comp measurable_snd).mul hH
  obtain ⟨B,hB⟩ := hW.bdd
  have hf (t : ℝ) (_ : t ∈ Ioc 0 T) : Integrable (Z t) τ := by
    have hMap : Measurable (fun x : Amb n => (t,x)) := measurable_const.prodMk measurable_id
    have hzt : Measurable (Z t) := by
      change Measurable (Function.uncurry Z ∘ (fun x => (t,x)))
      exact hZ.comp hMap
    apply Integrable.of_bound hzt.aestronglyMeasurable B
    filter_upwards [pair.2.2.1.2.1] with x hx
    change ‖W x*h (scalePrimitive X.scale t x/s)‖ ≤ B
    rw [norm_mul,Real.norm_of_nonneg (hRange _).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hRange _).2).trans (hB x hx)
  obtain ⟨Q,hQ,hQE⟩ := moving_stress_primitive_gradient_borel hn pair hZ hf
  obtain ⟨U,dU,hU,hdU,hUE⟩ := actual_common_high_cutoff_borel X hs
  let dw := Transport.commonGradient X
  have hdw : AEMeasurable dw τ := (commonGradient_integrable X hs.le).aemeasurable
  let D := hdw.mk dw
  let V (q : ℝ × Amb n) := U q.1 q.2 • D q.2+W q.2 • dU q.1 q.2
  let P (q : ℝ × Amb n) := ⟪V q,A q.2 (Q q)⟫_ℝ
  have hV : Measurable V := (hU.smul (hdw.measurable_mk.comp measurable_snd)).add
    ((hW.meas.comp measurable_snd).smul hdU)
  have hAct : Continuous (fun q : End n × Amb n => q.1 q.2) := continuous_fst.clm_apply continuous_snd
  have hA : Measurable (fun q : ℝ × Amb n => A q.2) := pair.2.1.continuous.measurable.comp measurable_snd
  have hP : Measurable P := hV.inner (hAct.measurable.comp (hA.prodMk hQ))
  refine ⟨fun t => ∫ x,P (t,x) ∂τ,hP.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro t ht
  unfold commonSecondMixed
  apply integral_congr_ae
  filter_upwards [pair.2.2.1.2.1,hdw.ae_eq_mk,hWL] with x hx hdx hw
  have hStrip : t ∈ Ioo 0 X.U := ⟨ht.1,by linarith only [ht.1,ht.2,hTU]⟩
  obtain ⟨hV₀,hdV₀⟩ := hUE _ hStrip _ hx
  change dw x = D x at hdx
  unfold P V
  dsimp only [Prod.fst,Prod.snd]
  rw [hV₀,hdV₀,hQE _ ht x,← hdx,hw]

set_option maxHeartbeats 2600000 in
theorem common_second_mixed_log (X : CommonPhysicalSources hn p pair s ι)
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (B : Transport.Range X (a/4) (96*b) T)
    (hT₁ : T ≤ 1) (hCut : 2*cutoffTime T ≤ X.U)
    (hSmall : (96*b)*(2^52:ℝ)*T^48 ≤ 1)
    (hN : (10^9:ℝ)*9 ≤ -Real.log T) (hLog : Real.log (96*b) ≤ 3*(-Real.log T))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition)
    (K : ι → ℝ) (hK : ∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ X.indices, (∫ x,⟪A x (roundH2Gradient (X.component i).u x),
      roundH2Gradient (X.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1)
    (hSupp : ∀ z ∉ Icc a b,h z = 0)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight) :
    let μ := volume.restrict (Iic (Real.log T))
    let Q := commonSecondMixed X h W ∘ Real.exp
    let F := commonPositivePrimitiveConstant (a/4) (96*b)*s*commonStressVariationBudget X K+
      commonCutoffErrorConstant (96*b) (D:ℝ)*s*commonWeightEnergyBudget X K/3
    Integrable Q μ ∧ (∫ w,|Q w| ∂μ) ≤ F := by
  intro μ Q F
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let Z := fun t => W*commonProfileMask X h t
  obtain ⟨B₀,hB₀⟩ := hW.bdd
  let N := max B₀ 0
  have hB : 0 ≤ N := le_max_right _ _
  have hH : Measurable (Function.uncurry (commonProfileMask X h)) :=
    hh.continuous.measurable.comp (common_primitive_borel X B.hs).1
  have hZ : Measurable (Function.uncurry Z) := (hW.meas.comp measurable_snd).mul hH
  have hNorm (t : ℝ) : ∀ᵐ x ∂τ, ‖Z t x‖ ≤ N := by
    filter_upwards [pair.2.2.1.2.1] with x hx
    change ‖W x*h (scalePrimitive X.scale t x/s)‖ ≤ N
    rw [norm_mul,Real.norm_of_nonneg (hRange _).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hRange _).2).trans ((hB₀ x hx).trans (le_max_left _ _))
  have hMem (t : ℝ) : MemLp (Z t) 2 τ := by
    have hMap : Measurable (fun x : Amb n => (t,x)) := measurable_const.prodMk measurable_id
    have hm : Measurable (Z t) := by
      change Measurable (Function.uncurry Z ∘ (fun x => (t,x)))
      exact hZ.comp hMap
    exact MemLp.of_bound hm.aestronglyMeasurable N (hNorm t)
  let f (t : ℝ) : Lp ℝ 2 τ := (hMem t).toLp (Z t)
  have hf (t : ℝ) : f t =ᵐ[τ] Z t := (hMem t).coeFn_toLp
  have hb := ha.trans_le hab
  have hLaw : X.law = τ.withDensity (fun x => ENNReal.ofReal (W x)) :=
    (withDensity_congr_ae (hWL.mono fun x hx => congrArg ENNReal.ofReal hx)).symm
  have hDom (t : ℝ) (ht : t ∈ Ioc 0 T) : (0 ≤ᵐ[τ] (f t : Amb n → ℝ)) ∧
      (∀ᵐ x ∂τ,f t x ≤ N) ∧ (τ.withDensity fun x => ENNReal.ofReal (f t x)) ≤
        X.law.restrict (centralBand (a/4) (96*b) s X.scale t) := by
    refine ⟨?_,?_,?_⟩
    · filter_upwards [hf t,pair.2.2.1.2.1] with x hx hx'
      rw [hx]
      exact mul_nonneg (hW.pos x hx') (hRange _).1
    · filter_upwards [hf t,hNorm t] with x hx hN
      rw [hx]
      exact (le_abs_self _).trans hN
    · let J := centralBand (a/4) (96*b) s X.scale t
      have hJ : MeasurableSet J := Transport.band_measurable X B.hs.le _ _ _
      rw [hLaw,restrict_withDensity hJ,← withDensity_indicator hJ]
      apply withDensity_mono
      filter_upwards [hf t,pair.2.2.1.2.1] with x hx hx'
      have hSM : (96*b)*(2^52:ℝ)*t^48 ≤ 1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity)).trans hSmall
      change ENNReal.ofReal (f t x) ≤ J.indicator (fun y => ENNReal.ofReal (W y)) x
      by_cases hIn : x ∈ J
      · rw [indicator_of_mem hIn,hx]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hW.pos x hx') (hRange _).2)
      · have h₀ : h (scalePrimitive X.scale t x/s) = 0 :=
          hSupp _ (fun hP => hIn (common_time_active_band X B.hs ht.1 (B.time ht).1 hSM hx' hP))
        rw [indicator_of_notMem hIn,hx]
        change ENNReal.ofReal (W x*h (scalePrimitive X.scale t x/s)) ≤ 0
        rw [h₀,mul_zero,ENNReal.ofReal_zero]
  have hW17 := actual_common_cutoff_energy_log_budget X B.hs B.hc B.hcc B.hT hT₁ B.hU B.small
    hCut hN hLog hD K hK hE hB f ((ae_time T).mono hDom)
  rw [Components.time_map B.hT,Real.isOpenEmbedding_exp.measurableEmbedding.lintegral_map] at hW17
  have hSet : {w : ℝ | Real.exp w ≤ T} = Iic (Real.log T) := by
    ext w
    exact (Real.le_log_iff_exp_le B.hT).symm
  rw [hSet] at hW17
  have hBig : (∫⁻ w,ENNReal.ofReal |Q w| ∂μ) ≤ ENNReal.ofReal F := by
    refine le_trans (le_of_eq ?_) hW17
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    apply congrArg (fun z : ℝ => ENNReal.ofReal |z|)
    change commonSecondMixed X h W (Real.exp w) = actualCommonCutoffEnergy X (f (Real.exp w)) (Real.exp w)
    unfold commonSecondMixed actualCommonCutoffEnergy
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    have he := stressHeatPrimitiveGradient_congr (hf (Real.exp w)) (Real.exp w) (cutoffTime (Real.exp w)) x
    change stressHeatPrimitiveGradient (weighted ρ) (f (Real.exp w)) (Real.exp w) (cutoffTime (Real.exp w)) x =
      stressHeatPrimitiveGradient (weighted ρ) (W*commonProfileMask X h (Real.exp w))
        (Real.exp w) (cutoffTime (Real.exp w)) x at he
    rw [he]
  obtain ⟨G,hG,hGE⟩ := common_second_mixed_borel X B.hs B.hU hh hRange hW hWL
  have hEq : G ∘ Real.exp =ᵐ[μ] Q :=
    (ae_restrict_mem measurableSet_Iic).mono fun w hw =>
      hGE _ ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hF : 0 ≤ F := by
    have hi (i : ι) (hi : i ∈ X.indices) : 0 ≤ K i := (sq_nonneg _).trans (hK i hi)
    have hV : 0 ≤ commonStressVariationBudget X K := Finset.sum_nonneg fun i hx => by
      have hε := (X.component i).ε_pos.le
      have hK₀ := hi i hx
      have hci := (X.positive i hx).le
      positivity
    have hO := commonGaussianOccupationConstant_nonneg B.hc B.hcc
    have h₀ := commonCutoffErrorConstant_nonneg (show 0 < 96*b by positivity) D.coe_nonneg
    have h₁ := commonWeightEnergyBudget_nonneg X K hK
    have hs := B.hs
    unfold F commonPositivePrimitiveConstant
    positivity
  exact signed_log_absolute (hG.comp Real.measurable_exp) hEq hF hBig

end YauGap.Geometry
