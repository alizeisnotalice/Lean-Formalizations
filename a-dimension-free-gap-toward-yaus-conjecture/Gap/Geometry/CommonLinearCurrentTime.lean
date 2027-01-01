module

public import Gap.Geometry.CommonLinearCutoffCurrent

/-! # Physical time energy of the weak current after a linear cutoff -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1500000 in
theorem common_linear_cutoff_current_time (B : Transport.Range S c C T)
    (H : ℝ → Amb n → ℝ) (D d : ℝ → Amb n → Amb n)
    (hH : ∀ t ∈ Ioc 0 T, VolumeHOne (H t) (D t))
    (hB : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, |H t x| ≤ 1)
    (hd : Measurable (Function.uncurry d))
    (hSupp : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d t x = 0)
    (he : ∀ t ∈ Ioc 0 T, (d t) =ᵐ[weighted ρ] fun x => H t x • Transport.commonGradient S x+S.weight x • D t x) :
    let M t := ∫ x in centralBand c C s S.scale t,commonCutoffRootCost S (D t) x ∂weighted ρ
    let J t := ∫ x,currentFisher A (d t) S.weight x ∂weighted ρ
    Integrable M (logTime T) →
    Integrable J (logTime T) ∧
      (∫ t,J t ∂logTime T) ≤
        2*commonBandLength c C*(∑ i ∈ S.indices,S.c i*(∫ x,componentFisherBase (S.component i) x ∂weighted ρ))+
          2*(∫ t,M t ∂logTime T) ∧
      ∀ t ∈ Ioc 0 T, ∀ h ∈ Ioc (0:ℝ) 1,
        RankOne.DualBound (h*t) (fun x => ρ x • A x (d t x))
          (Real.sqrt (Components.traceConstant C*s*h^(49/100 : ℝ)*J t)) := by
  intro M J hMI
  let τ := weighted ρ
  let ν := logTime T
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let U t := centralBand c C s S.scale t
  let E t := ∫ x in U t, commonFisherBase S x ∂τ
  let F t x := currentFisher A (d t) S.weight x
  let W := ∑ i ∈ S.indices,S.c i*(S.component i).M^4
  have hW : 0 ≤ W := Finset.sum_nonneg fun i hi => mul_nonneg (S.positive i hi).le
    (pow_nonneg (S.component i).M_nonneg _)
  have hW₀ := (S.weight_bounded B.hs.le).1
  have hWm := (S.weight_bounded B.hs.le).2.1
  have hWb : ∀ᵐ x ∂τ, 0 ≤ S.weight x ∧ S.weight x ≤ W :=
    (S.weight_bounded B.hs.le).2.2.mono fun x hx => ⟨hW₀ x,hx⟩
  have hBaseN : 0 ≤ᵐ[τ] commonFisherBase S := pair.2.2.1.2.1.mono fun x hx =>
    add_nonneg (hW₀ x) (div_nonneg ((pair.2.2.2 x hx).2.1.2.2.1 _) (hW₀ x))
  obtain ⟨hBase,hBaseBd⟩ := common_fisher_base_budget S B.hs
  obtain ⟨hEI,hEB⟩ := common_fixed_band_integral_ae B pair.2.2.1.2.1 hBase hBaseN
  have hAp : Continuous (fun q : Amb n × Amb n => A q.1 q.2) :=
    (pair.2.1.continuous.comp continuous_fst).clm_apply continuous_snd
  have hD : Measurable (fun q : ℝ × Amb n => A q.2 (d q.1 q.2)) :=
    hAp.measurable.comp (measurable_snd.prodMk hd)
  have hWJ := hWm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := τ))
  have hFm : AEStronglyMeasurable (Function.uncurry F) (ν.prod τ) :=
    ((hD.inner hd).aemeasurable.div hWJ.aemeasurable).aestronglyMeasurable
  have hMM (t : ℝ) (ht : t ∈ Ioc 0 T) : Integrable (commonCutoffRootCost S (D t)) (τ.restrict (U t)) :=
    (actual_central_cutoff_wedge_cost hn p pair (hH t ht) hW hWm hWb
      (show Continuous (fun _ : Amb n => (0 : RankThree n)) from continuous_const) (U t)).1
  have hSlice (t : ℝ) (ht : t ∈ Ioc 0 T) :
      Integrable (F t) τ ∧ 0 ≤ J t ∧ J t ≤ 2*E t+2*M t := by
    have hDom := common_linear_cutoff_current_point B (H t) (D t) (d t) (hB t ht) (hSupp t ht) (he t ht)
    let P x := 2*commonFisherBase S x+2*commonCutoffRootCost S (D t) x
    have hUm := Transport.band_measurable S B.hs.le c C t
    have hP : Integrable P (τ.restrict (U t)) :=
      (hBase.integrableOn.const_mul _).add ((hMM t ht).const_mul _)
    have hFt : Measurable (d t) := hd.comp (measurable_const.prodMk measurable_id)
    have hAt : Measurable (fun x => A x (d t x)) := hAp.measurable.comp (measurable_id.prodMk hFt)
    have hFT : AEStronglyMeasurable (F t) τ :=
      ((hAt.inner hFt).aemeasurable.div hWm.aemeasurable).aestronglyMeasurable
    have hPi : Integrable ((U t).indicator P) τ := (integrable_indicator_iff hUm).mpr hP
    have hFi : Integrable (F t) τ := hPi.mono' hFT (hDom.mono fun x hx => by
      change ‖currentFisher A (d t) S.weight x‖ ≤ _
      rw [Real.norm_of_nonneg hx.1]
      exact hx.2)
    refine ⟨hFi,integral_nonneg_of_ae (hDom.mono fun _ hx => hx.1),?_⟩
    have hv := integral_mono_ae hFi hPi (hDom.mono fun _ hx => hx.2)
    rw [integral_indicator hUm] at hv
    dsimp only [P] at hv
    rwa [integral_add (hBase.integrableOn.const_mul _) ((hMM t ht).const_mul _),integral_const_mul,integral_const_mul] at hv
  have hDom : ∀ᵐ t ∂ν, 0 ≤ J t ∧ J t ≤ 2*E t+2*M t :=
    (Comparison.ae_time T).mono fun t ht => (hSlice t ht).2
  have hBound : Integrable (fun t => 2*E t+2*M t) ν := (hEI.const_mul _).add (hMI.const_mul _)
  have hJI : Integrable J ν := hBound.mono' hFm.integral_prod_right' (hDom.mono fun _ ht => by
    rw [Real.norm_of_nonneg ht.1]
    exact ht.2)
  refine ⟨hJI,?_,?_⟩
  · have h := integral_mono_ae hJI hBound (hDom.mono fun _ ht => ht.2)
    rw [integral_add (hEI.const_mul _) (hMI.const_mul _),integral_const_mul,integral_const_mul] at h
    have hE := hEB.trans (mul_le_mul_of_nonneg_left hBaseBd (commonBandLength_nonneg B.hc B.hcc))
    nlinarith only [h,hE]
  · intro t ht h hh
    refine common_weak_current_dual B ht hh
      (hd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (hSupp t ht) ?_ (hSlice t ht).1
    filter_upwards [he t ht] with x hx hz
    rw [hx,Transport.commonGradient_zero S hz,hz,smul_zero,zero_smul,add_zero]

end YauGap.Geometry
