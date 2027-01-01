module

public import Gap.Geometry.CommonSquarePhysicalJet
public import Gap.Geometry.CommonPhysicalTensorTrace

/-! # The original Fisher budget supplies both lower-rank weak charges -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

private theorem commonFisher_aestronglyMeasurable (S : CommonPhysicalSources hn p pair s ι)
    {τ : Measure (Amb n)} {j : Amb n → Amb n} (hW : AEStronglyMeasurable S.weight τ)
    (hj : AEStronglyMeasurable j τ) : AEStronglyMeasurable (currentFisher A j S.weight) τ := by
  have hApply : Continuous (fun q : Amb n × Amb n => A q.1 q.2) :=
    (pair.2.1.continuous.comp continuous_fst).clm_apply continuous_snd
  have hMeas := hApply.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hj)
  exact ((hMeas.inner hj).aemeasurable.div hW.aemeasurable).aestronglyMeasurable

set_option maxHeartbeats 1250000 in
theorem common_square_scalar_m18_slice (B : Transport.Range S c C T) {t : ℝ} (ht : t ∈ Ioc 0 T)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hF : ∀ r, |f r| ≤ 1) (hSupp : ∀ r ∉ Icc c C, f r = 0)
    {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : Measurable g) (hd : Measurable d)
    (he : g =ᵐ[weighted ρ] fun x => S.weight x*(commonScaleFactor S f t x)^2)
    (he' : d =ᵐ[weighted ρ] fun x => (commonScaleFactor S f t x)^2 • Transport.commonGradient S x +
      S.weight x • ((2*commonScaleFactor S f t x) • commonScaleFactorGrad S f t x)) :
    Integrable (fun x => g x^2/S.weight x) (weighted ρ) ∧ Integrable (currentFisher A d S.weight) (weighted ρ) ∧
    ∀ᵐ x ∂weighted ρ, 0 ≤ g x^2/S.weight x ∧ 0 ≤ currentFisher A d S.weight x ∧
      g x^2/S.weight x+currentFisher A d S.weight x ≤
        commonCutoffFisher S (commonScaleFactor S f t) (commonScaleFactorGrad S f t) x := by
  let τ := weighted ρ
  let α := commonScaleFactor S f t
  let D := commonScaleFactorGrad S f t
  let U := centralBand c C s S.scale t
  let Q x := g x^2/S.weight x
  let R := currentFisher A d S.weight
  have hW₀ := (S.weight_bounded B.hs.le).1
  have hWm := (S.weight_bounded B.hs.le).2.1
  have h0 : ∀ᵐ x ∂τ, 0 ≤ Q x ∧ 0 ≤ R x ∧ Q x+R x ≤ commonCutoffFisher S α D x := by
    filter_upwards [he,he',pair.2.2.1.2.1] with x hx hx' hr
    obtain ⟨_,hQ,hR⟩ := common_square_cutoff_m18_inputs_point S B.hs hr (hF (S.scale t x/s)) (D x)
    change g x = S.weight x*(α x)^2 at hx
    change d x = (α x)^2 • Transport.commonGradient S x+S.weight x • ((2*α x) • D x) at hx'
    unfold Q R currentFisher commonCutoffFisher
    rw [hx,hx']
    exact ⟨hQ.1,hR.1,add_le_add hQ.2 hR.2⟩
  have hUi := Transport.band_measurable S B.hs.le c C t
  have hDom := common_cutoffFisher_pointwise B (ae_of_all _ fun _ => hF _)
    (ae_of_all _ fun _ hx => common_scale_factor_zero B ht hSupp hx)
  obtain ⟨hBase,_⟩ := common_fisher_base_budget S B.hs
  let M := ∑ i ∈ S.indices,S.c i*(S.component i).M^4
  have hM : 0 ≤ M := Finset.sum_nonneg fun i hi => mul_nonneg (S.positive i hi).le
    (pow_nonneg (S.component i).M_nonneg _)
  have hWB : ∀ᵐ x ∂τ, 0 ≤ S.weight x ∧ S.weight x ≤ M :=
    (S.weight_bounded B.hs.le).2.2.mono fun x hx => ⟨hW₀ x,hx⟩
  have htU : t ∈ Ioc 0 S.U := ⟨ht.1,by linarith only [ht.1,(B.time ht).1]⟩
  have hD := actual_common_scale_factor_HOne S B.hs htU hf hfC
  have hRoot : Integrable (commonCutoffRootCost S D) τ := by
    change Integrable (fun x => S.weight x*⟪A x (commonScaleFactorGrad S f t x),commonScaleFactorGrad S f t x⟫_ℝ) (weighted ρ)
    simpa only [Measure.restrict_univ] using (actual_central_cutoff_wedge_cost hn p pair hD hM hWm hWB
      (show Continuous (fun _ : Amb n => (0 : RankThree n)) from continuous_const) Set.univ).1
  have hBound := ((hBase.indicator hUi).const_mul (2:ℝ)).add (hRoot.const_mul (8:ℝ))
  have hQm : AEStronglyMeasurable Q τ := ((hg.aemeasurable.pow_const 2).div hWm.aemeasurable).aestronglyMeasurable
  have hRm := commonFisher_aestronglyMeasurable S hWm (hd.aestronglyMeasurable (μ := τ))
  refine ⟨hBound.mono' hQm ?_,hBound.mono' hRm ?_,h0⟩
  · filter_upwards [h0,hDom] with x hx he
    change ‖Q x‖ ≤ 2*U.indicator (commonFisherBase S) x+8*commonCutoffRootCost S D x
    rw [Real.norm_of_nonneg hx.1]
    exact (le_add_of_nonneg_right hx.2.1).trans (hx.2.2.trans he)
  · filter_upwards [h0,hDom] with x hx he
    change ‖R x‖ ≤ 2*U.indicator (commonFisherBase S) x+8*commonCutoffRootCost S D x
    rw [Real.norm_of_nonneg hx.2.1]
    exact (le_add_of_nonneg_left hx.1).trans (hx.2.2.trans he)

private theorem integrate_nonnegative_time_budget {X : Type*} [MeasurableSpace X]
    (τ : Measure X) [SFinite τ] (ν : Measure ℝ) (f H : ℝ → X → ℝ)
    (hm : AEStronglyMeasurable (Function.uncurry f) (ν.prod τ))
    (hf : ∀ᵐ t ∂ν, Integrable (f t) τ ∧ (∀ᵐ x ∂τ, 0 ≤ f t x ∧ f t x ≤ H t x))
    (hFin : (∫⁻ t,∫⁻ x,ENNReal.ofReal (H t x) ∂τ ∂ν) < ⊤) :
    Integrable (fun t => ∫ x,f t x ∂τ) ν ∧
      ENNReal.ofReal (∫ t,∫ x,f t x ∂τ ∂ν) ≤ ∫⁻ t,∫⁻ x,ENNReal.ofReal (H t x) ∂τ ∂ν := by
  let E t := ∫ x,f t x ∂τ
  have hE₀ : 0 ≤ᵐ[ν] E := hf.mono fun t ht => integral_nonneg_of_ae (ht.2.mono fun _ hx => hx.1)
  have hCost : (∫⁻ t,ENNReal.ofReal (E t) ∂ν) ≤ ∫⁻ t,∫⁻ x,ENNReal.ofReal (H t x) ∂τ ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [hf] with t ht
    change ENNReal.ofReal (∫ x,f t x ∂τ) ≤ _
    rw [ofReal_integral_eq_lintegral_ofReal ht.1 (ht.2.mono fun _ hx => hx.1)]
    exact lintegral_mono_ae (ht.2.mono fun _ hx => ENNReal.ofReal_le_ofReal hx.2)
  have hI : Integrable E ν := ⟨hm.integral_prod_right',(hasFiniteIntegral_iff_ofReal hE₀).mpr
    (hCost.trans_lt hFin)⟩
  exact ⟨hI,(ofReal_integral_eq_lintegral_ofReal hI hE₀).trans_le hCost⟩

set_option maxHeartbeats 1450000 in
theorem common_square_scalar_m18_time (B : Transport.Range S c C T)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hF : ∀ r, |f r| ≤ 1) (hSupp : ∀ r ∉ Icc c C, f r = 0)
    (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n)
    (hg : Measurable (Function.uncurry g)) (hd : Measurable (Function.uncurry d))
    (he : ∀ t ∈ Ioc 0 T,g t =ᵐ[weighted ρ] fun x => S.weight x*(commonScaleFactor S f t x)^2)
    (he' : ∀ t ∈ Ioc 0 T,d t =ᵐ[weighted ρ] fun x => (commonScaleFactor S f t x)^2 • Transport.commonGradient S x+
      S.weight x • ((2*commonScaleFactor S f t x) • commonScaleFactorGrad S f t x)) :
    let H t x := commonCutoffFisher S (commonScaleFactor S f t) (commonScaleFactorGrad S f t) x
    let M := ∫⁻ t,∫⁻ x,ENNReal.ofReal (H t x) ∂weighted ρ ∂logTime T
    M < ⊤ →
    Integrable (fun t => Components.cost S (g t)) (logTime T) ∧
    Integrable (fun t => ∫ x,currentFisher A (d t) S.weight x ∂weighted ρ) (logTime T) ∧
    ENNReal.ofReal (∫ t,Components.cost S (g t) ∂logTime T) ≤ M ∧
    ENNReal.ofReal (∫ t,∫ x,currentFisher A (d t) S.weight x ∂weighted ρ ∂logTime T) ≤ M := by
  intro H M hFin
  let τ := weighted ρ
  let ν := logTime T
  let Q t x := (g t x)^2/S.weight x
  let R t := currentFisher A (d t) S.weight
  have : IsProbabilityMeasure τ := pair.2.2.1.1
  have hW := (S.weight_bounded B.hs.le).2.1.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := τ))
  have hQm : AEStronglyMeasurable (Function.uncurry Q) (ν.prod τ) :=
    ((hg.aemeasurable.pow_const 2).div hW.aemeasurable).aestronglyMeasurable
  have hAp : Continuous (fun q : Amb n × Amb n => A q.1 q.2) :=
    (pair.2.1.continuous.comp continuous_fst).clm_apply continuous_snd
  have hDR : Measurable (fun q : ℝ × Amb n => A q.2 (d q.1 q.2)) :=
    hAp.measurable.comp (measurable_snd.prodMk hd)
  have hRm : AEStronglyMeasurable (Function.uncurry R) (ν.prod τ) :=
    ((hDR.inner hd).aemeasurable.div hW.aemeasurable).aestronglyMeasurable
  have hSlice (t : ℝ) (ht : t ∈ Ioc 0 T) := common_square_scalar_m18_slice B ht hf hfC hF hSupp
    (hg.comp (measurable_const.prodMk measurable_id)) (hd.comp (measurable_const.prodMk measurable_id)) (he t ht) (he' t ht)
  have hQ : ∀ᵐ t ∂ν, Integrable (Q t) τ ∧ ∀ᵐ x ∂τ, 0 ≤ Q t x ∧ Q t x ≤ H t x :=
    (Comparison.ae_time T).mono fun t ht => ⟨(hSlice t ht).1,(hSlice t ht).2.2.mono fun x hx =>
      ⟨hx.1,(le_add_of_nonneg_right hx.2.1).trans hx.2.2⟩⟩
  have hR : ∀ᵐ t ∂ν, Integrable (R t) τ ∧ ∀ᵐ x ∂τ, 0 ≤ R t x ∧ R t x ≤ H t x :=
    (Comparison.ae_time T).mono fun t ht => ⟨(hSlice t ht).2.1,(hSlice t ht).2.2.mono fun x hx =>
      ⟨hx.2.1,(le_add_of_nonneg_left hx.1).trans hx.2.2⟩⟩
  obtain ⟨hQi,hQB⟩ := integrate_nonnegative_time_budget τ ν Q H hQm hQ hFin
  obtain ⟨hRi,hRB⟩ := integrate_nonnegative_time_budget τ ν R H hRm hR hFin
  exact ⟨hQi,hRi,hQB,hRB⟩

end YauGap.Geometry
