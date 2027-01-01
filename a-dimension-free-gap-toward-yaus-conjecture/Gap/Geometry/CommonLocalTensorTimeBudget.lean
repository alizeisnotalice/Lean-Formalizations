module

public import Gap.Core.Components.LogTime
public import Gap.Endpoint.ActualCommonOverlap

/-! # Fixed physical energy can be summed over the actual common moving band -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection
  YauGap.Recovery YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

def commonBandLength (c C : ℝ) : ℝ :=
  8*Real.log (C/c)+Real.log ((2^52 : ℝ)*C/c)/48

theorem commonBandLength_nonneg (hc : 0 < c) (hcc : c ≤ C) : 0 ≤ commonBandLength c C := by
  have hC := hc.trans_le hcc
  have hlog := Real.log_nonneg ((one_le_div hc).mpr hcc)
  have hlog' : 0 ≤ Real.log ((2^52 : ℝ)*C/c) :=
    Real.log_nonneg ((one_le_div hc).mpr (hcc.trans (le_mul_of_one_le_left hC.le (by norm_num))))
  unfold commonBandLength
  positivity

private theorem band_lintegral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {τ : Measure ℝ} [SFinite τ] {D : Set (ℝ × X)} (hD : MeasurableSet D)
    {H : ℝ≥0∞} (hH : H ≠ ⊤) (hwidth : ∀ᵐ x ∂μ, τ {r | (r,x) ∈ D} ≤ H)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, ∫⁻ x in {x | (r,x) ∈ D}, f x ∂μ ∂τ) ≤ H * ∫⁻ x,f x ∂μ := by
  let F (q : ℝ × X) := D.indicator (fun p => f p.2) q
  have hF : Measurable F := (hf.comp measurable_snd).indicator hD
  have hp (r : ℝ) : (∫⁻ x in {x | (r,x) ∈ D}, f x ∂μ) = ∫⁻ x,F (r,x) ∂μ := by
    have hm : MeasurableSet {x | (r,x) ∈ D} := hD.preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator hm]
    rfl
  simp_rw [hp]
  rw [lintegral_lintegral_swap hF.aemeasurable,← lintegral_const_mul' _ _ hH]
  apply lintegral_mono_ae
  filter_upwards [hwidth] with x hx
  have hxD : MeasurableSet {r | (r,x) ∈ D} := hD.preimage (measurable_id.prodMk measurable_const)
  have he : (fun r => F (r,x)) = {r | (r,x) ∈ D}.indicator (fun _ => f x) := rfl
  rw [he,lintegral_indicator hxD,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    mul_comm (f x)]
  exact mul_le_mul_left hx _

private theorem measurable_moving_band {X : Type*} [MeasurableSpace X] {v : ℝ → X → ℝ}
    (c C s : ℝ) (h : Measurable (Function.uncurry v)) {m : ℝ → ℝ} (hm : Measurable m) :
    MeasurableSet {q : ℝ × X | q.2 ∈ centralBand c C s v (m q.1)} := by
  have he : Measurable (fun q : ℝ × X => (m q.1,q.2)) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  have hv : Measurable (fun q : ℝ × X => v (m q.1) q.2) := h.comp he
  exact (measurableSet_le measurable_const hv).inter (measurableSet_le hv measurable_const)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1400 in
set_option backward.isDefEq.respectTransparency false in
theorem common_fixed_band_lintegral (B : Transport.Range S c C T)
    {μ : Measure (Amb n)} [SFinite μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {f : Amb n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r in {r | Real.exp r ≤ T}, ∫⁻ x in centralBand c C s S.scale (Real.exp r), f x ∂μ) ≤
      ENNReal.ofReal (commonBandLength c C) * ∫⁻ x,f x ∂μ := by
  let τ : Measure ℝ := volume.restrict {r | Real.exp r ≤ T}
  let v : ℝ → Amb n → ℝ := S.scale
  let D := {q : ℝ × Amb n | q.2 ∈ centralBand c C s v (Real.exp q.1)}
  have hm : Measurable (Function.uncurry v) := S.scale_joint_measurable B.hs.le
  have hD : MeasurableSet D := measurable_moving_band c C s hm Real.measurable_exp
  have hWidth : ∀ᵐ x ∂μ, τ {r | (r,x) ∈ D} ≤ ENNReal.ofReal (commonBandLength c C) := by
    filter_upwards [hμ] with x hx
    have hH : MeasurableSet {r | (r,x) ∈ D} := hD.preimage (measurable_id.prodMk measurable_const)
    change (volume.restrict {r | Real.exp r ≤ T}) {r | (r,x) ∈ D} ≤ _
    rw [Measure.restrict_apply hH]
    have hSet : {r | (r,x) ∈ D} ∩ {r | Real.exp r ≤ T} =
        {r | Real.exp r ≤ T ∧ c*s ≤ v (Real.exp r) x ∧ v (Real.exp r) x ≤ C*s} := by
      ext r
      exact and_comm
    rw [hSet]
    exact S.log_band_length B.hs hx B.hc B.hcc B.hU
  exact band_lintegral_le (μ := μ) (τ := τ) (D := D) hD ENNReal.ofReal_ne_top hWidth hf

private theorem measurable_setIntegral_series {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {D : Set (ℝ × X)} (hD : MeasurableSet D) {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun t => ∫ x in {x | (t,x) ∈ D}, f x ∂μ) := by
  let F := D.indicator (fun q : ℝ × X => f q.2)
  have hF : StronglyMeasurable F := ((hf.comp measurable_snd).indicator hD).stronglyMeasurable
  have hm : Measurable (fun t => ∫ x, F (t,x) ∂μ) := hF.integral_prod_right'.measurable
  convert hm using 1
  ext t
  have hB : MeasurableSet {x | (t,x) ∈ D} := hD.preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator hB]
  rfl

set_option maxHeartbeats 1000000 in
theorem common_fixed_band_measurable (B : Transport.Range S c C T)
    {μ : Measure (Amb n)} [SFinite μ] {f : Amb n → ℝ} (hf : Measurable f) :
    Measurable (fun t => ∫ x in centralBand c C s S.scale t, f x ∂μ) := by
  let v : ℝ → Amb n → ℝ := S.scale
  let D := {q : ℝ × Amb n | q.2 ∈ centralBand c C s v q.1}
  have hv : Measurable (Function.uncurry v) := S.scale_joint_measurable B.hs.le
  have hD : MeasurableSet D := measurable_moving_band (v := v) c C s hv (m := id) measurable_id
  exact measurable_setIntegral_series (μ := μ) (D := D) hD hf

set_option maxHeartbeats 900000 in
theorem common_fixed_band_integral (B : Transport.Range S c C T)
    {μ : Measure (Amb n)} [SFinite μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {f : Amb n → ℝ} (hf : Measurable f) (hfi : Integrable f μ) (hfN : 0 ≤ᵐ[μ] f) :
    let F t := ∫ x in centralBand c C s S.scale t, f x ∂μ
    Integrable F (logTime T) ∧ (∫ t, F t ∂logTime T) ≤ commonBandLength c C * ∫ x,f x ∂μ := by
  intro F
  let ν : Measure ℝ := logTime T
  have hFm : Measurable F := common_fixed_band_measurable B hf
  have hFN (t : ℝ) : 0 ≤ F t := integral_nonneg_of_ae (ae_restrict_of_ae hfN)
  have hEq (t : ℝ) : ENNReal.ofReal (F t) =
      ∫⁻ x in centralBand c C s S.scale t, ENNReal.ofReal (f x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (ae_restrict_of_ae hfN)
  have hL : (∫⁻ t, ENNReal.ofReal (F t) ∂ν) ≤
      ENNReal.ofReal (commonBandLength c C * ∫ x,f x ∂μ) := by
    change (∫⁻ t, ENNReal.ofReal (F t) ∂logTime T) ≤ _
    rw [Components.time_map B.hT,Real.isOpenEmbedding_exp.measurableEmbedding.lintegral_map,
      ENNReal.ofReal_mul (commonBandLength_nonneg B.hc B.hcc),ofReal_integral_eq_lintegral_ofReal hfi hfN]
    simp_rw [hEq]
    exact common_fixed_band_lintegral B hμ (ENNReal.measurable_ofReal.comp hf)
  have hI : Integrable F ν :=
    ⟨hFm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hFN)).mpr
      (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hFN)] at hL
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (commonBandLength_nonneg B.hc B.hcc) (integral_nonneg_of_ae hfN))).mp hL

set_option maxHeartbeats 1000000 in
theorem common_fixed_band_lintegral_measurable (B : Transport.Range S c C T)
    {μ : Measure (Amb n)} [SFinite μ] {f : Amb n → ℝ≥0∞} (hf : AEMeasurable f μ) :
    Measurable (fun t => ∫⁻ x in centralBand c C s S.scale t, f x ∂μ) := by
  let v : ℝ → Amb n → ℝ := S.scale
  let D := {q : ℝ × Amb n | q.2 ∈ centralBand c C s v q.1}
  have hv : Measurable (Function.uncurry v) := S.scale_joint_measurable B.hs.le
  have hD : MeasurableSet D := measurable_moving_band (v := v) c C s hv (m := id) measurable_id
  let F := D.indicator (fun q : ℝ × Amb n => hf.mk f q.2)
  have hF : Measurable F := (hf.measurable_mk.comp measurable_snd).indicator hD
  have hm : Measurable (fun t => ∫⁻ x, F (t,x) ∂μ) := hF.lintegral_prod_right'
  convert hm using 1
  ext t
  have hB : MeasurableSet (centralBand c C s v t) := Transport.band_measurable S B.hs.le c C t
  rw [lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk),← lintegral_indicator hB]
  rfl

set_option maxHeartbeats 1200000 in
theorem common_fixed_band_time_lintegral (B : Transport.Range S c C T)
    {μ : Measure (Amb n)} [SFinite μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {f : Amb n → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ t, ∫⁻ x in centralBand c C s S.scale t, f x ∂μ ∂logTime T) ≤
      ENNReal.ofReal (commonBandLength c C) * ∫⁻ x,f x ∂μ := by
  let F := hf.mk f
  have hF : Measurable F := hf.measurable_mk
  have hEq (t : ℝ) : (∫⁻ x in centralBand c C s S.scale t, f x ∂μ) =
      ∫⁻ x in centralBand c C s S.scale t, F x ∂μ :=
    lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk)
  simp_rw [hEq]
  rw [lintegral_congr_ae hf.ae_eq_mk,Components.time_map B.hT,
    Real.isOpenEmbedding_exp.measurableEmbedding.lintegral_map]
  exact common_fixed_band_lintegral B hμ hF

set_option maxHeartbeats 1000000 in
theorem common_fixed_band_integral_ae (B : Transport.Range S c C T)
    {μ : Measure (Amb n)} [SFinite μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {f : Amb n → ℝ} (hfi : Integrable f μ) (hfN : 0 ≤ᵐ[μ] f) :
    let F t := ∫ x in centralBand c C s S.scale t, f x ∂μ
    Integrable F (logTime T) ∧ (∫ t, F t ∂logTime T) ≤ commonBandLength c C * ∫ x,f x ∂μ := by
  intro F
  let hf := hfi.aemeasurable
  let f' := hf.mk f
  have he := hf.ae_eq_mk
  have hfi' : Integrable f' μ := hfi.congr he
  have hN' : 0 ≤ᵐ[μ] f' := by
    filter_upwards [hfN,he] with x hx he
    change 0 ≤ f x at hx
    change 0 ≤ f' x
    exact hx.trans_eq he
  have hEq : F = fun t => ∫ x in centralBand c C s S.scale t, f' x ∂μ :=
    funext fun _ => integral_congr_ae (ae_restrict_of_ae he)
  rw [hEq,integral_congr_ae he]
  exact common_fixed_band_integral B hμ hf.measurable_mk hfi' hN'

end YauGap.Geometry
