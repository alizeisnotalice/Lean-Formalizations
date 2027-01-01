module

public import Gap.Geometry.CommonCurlComponentSum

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
theorem common_occupation_band_lintegral (hs : 0 < s) (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hTU : 2*T ≤ S.U)
    {μ : Measure (Amb n)} [SFinite μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {f : Amb n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r in {r | Real.exp r ≤ T}, ∫⁻ x in centralBand c C s S.scale (Real.exp r), f x ∂μ) ≤
      ENNReal.ofReal (commonBandLength c C) * ∫⁻ x,f x ∂μ := by
  let τ : Measure ℝ := volume.restrict {r | Real.exp r ≤ T}
  let v : ℝ → Amb n → ℝ := S.scale
  let D := {q : ℝ × Amb n | q.2 ∈ centralBand c C s v (Real.exp q.1)}
  have hm : Measurable (Function.uncurry v) := S.scale_joint_measurable hs.le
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
    exact S.log_band_length hs hx hc hcc hTU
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
theorem common_occupation_band_measurable (hs : 0 < s) (c C : ℝ)
    {μ : Measure (Amb n)} [SFinite μ] {f : Amb n → ℝ} (hf : Measurable f) :
    Measurable (fun t => ∫ x in centralBand c C s S.scale t, f x ∂μ) := by
  let v : ℝ → Amb n → ℝ := S.scale
  let D := {q : ℝ × Amb n | q.2 ∈ centralBand c C s v q.1}
  have hv : Measurable (Function.uncurry v) := S.scale_joint_measurable hs.le
  have hD : MeasurableSet D := measurable_moving_band (v := v) c C s hv (m := id) measurable_id
  exact measurable_setIntegral_series (μ := μ) (D := D) hD hf

set_option maxHeartbeats 900000 in
theorem common_occupation_band_integral (hs : 0 < s) (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hTU : 2*T ≤ S.U)
    {μ : Measure (Amb n)} [SFinite μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {f : Amb n → ℝ} (hf : Measurable f) (hfi : Integrable f μ) (hfN : 0 ≤ᵐ[μ] f) :
    let F t := ∫ x in centralBand c C s S.scale t, f x ∂μ
    Integrable F (logTime T) ∧ (∫ t, F t ∂logTime T) ≤ commonBandLength c C * ∫ x,f x ∂μ := by
  intro F
  let ν : Measure ℝ := logTime T
  have hFm : Measurable F := common_occupation_band_measurable (S := S) hs c C hf
  have hFN (t : ℝ) : 0 ≤ F t := integral_nonneg_of_ae (ae_restrict_of_ae hfN)
  have hEq (t : ℝ) : ENNReal.ofReal (F t) =
      ∫⁻ x in centralBand c C s S.scale t, ENNReal.ofReal (f x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (ae_restrict_of_ae hfN)
  have hL : (∫⁻ t, ENNReal.ofReal (F t) ∂ν) ≤
      ENNReal.ofReal (commonBandLength c C * ∫ x,f x ∂μ) := by
    change (∫⁻ t, ENNReal.ofReal (F t) ∂logTime T) ≤ _
    rw [Components.time_map hT,Real.isOpenEmbedding_exp.measurableEmbedding.lintegral_map,
      ENNReal.ofReal_mul (commonBandLength_nonneg hc hcc),ofReal_integral_eq_lintegral_ofReal hfi hfN]
    simp_rw [hEq]
    exact common_occupation_band_lintegral hs hc hcc hT hTU hμ (ENNReal.measurable_ofReal.comp hf)
  have hI : Integrable F ν :=
    ⟨hFm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hFN)).mpr
      (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hFN)] at hL
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (commonBandLength_nonneg hc hcc) (integral_nonneg_of_ae hfN))).mp hL

set_option maxHeartbeats 1000000 in
theorem common_occupation_band_integral_ae (hs : 0 < s) (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hTU : 2*T ≤ S.U)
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
  exact common_occupation_band_integral hs hc hcc hT hTU hμ hf.measurable_mk hfi' hN'

set_option maxHeartbeats 1100000 in
theorem actual_common_occupation_curl_component_time (hs : 0 < s) (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hTU : 2*T ≤ S.U)
    (O : CommonObstacle hn p pair s) (y : RoundDomain n)
    (hEq : weightedH2Value p O.q = weightedH2X p pair.1.continuous s y) :
    let J t := (∫ x in centralBand c C s S.scale t, hsSq (componentCorrected O y x) ∂round n)+
      s^2*t*(∫ x in centralBand c C s S.scale t, ‖roundH2Gradient y x‖^2 ∂round n)+
      s*(∫ x in centralBand c C s S.scale t, componentCurlEnergy O x ∂weighted ρ)
    Integrable J (logTime T) ∧ (∫ t,J t ∂logTime T) ≤ commonBandLength c C *
      (‖roundGraphCorrectedTensor A pair.2.1.continuous s y‖^2+
        s^2*T*‖roundH2Gradient y‖^2+s*(∫ x,componentCurlEnergy O x ∂weighted ρ)) := by
  intro J
  let μ := round n
  let τ := weighted ρ
  let ν := logTime T
  let Z := roundGraphCorrectedTensor A pair.2.1.continuous s y
  let C₁ t := ∫ x in centralBand c C s S.scale t, hsSq (componentCorrected O y x) ∂μ
  let C₂ t := ∫ x in centralBand c C s S.scale t, ‖roundH2Gradient y x‖^2 ∂μ
  let C₃ t := ∫ x in centralBand c C s S.scale t,componentCurlEnergy O x ∂τ
  have : IsProbabilityMeasure τ := pair.2.2.1.1
  have hZ := componentCorrected_ae O y hEq
  have hZI : Integrable (fun x => hsSq (componentCorrected O y x)) μ :=
    ((Lp.memLp Z).integrable_norm_pow (by norm_num)).congr
    (hZ.mono fun x hx => congrArg (fun z : TensorCoordinates n => ‖z‖^2) hx)
  have hG := (Lp.memLp (roundH2Gradient y)).integrable_norm_pow (by norm_num)
  have hU : ∀ᵐ x ∂τ, weightedH2Value p O.u x ≤ O.M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le O.ε_pos.le O.obstacle_eq,O.source_bound] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hEi : Integrable (componentCurlEnergy O) τ :=
    (obstacleRelativeEnergy_integrable p pair O.u O.b O.M hU).add
      ((roundGraph_stressEnergy_integrable p pair O.q).const_mul _)
  have hE₀ : 0 ≤ᵐ[τ] componentCurlEnergy O := by
    filter_upwards [obstacleRelativeEnergy_nonneg p pair O.u O.b,pair.2.2.1.2.1] with x hx hr
    exact add_nonneg hx (mul_nonneg (by positivity) ((pair.2.2.2 x hr).2.1.2.2.1 _))
  obtain ⟨hC₁,hC₁'⟩ := common_occupation_band_integral_ae hs hc hcc hT hTU (round_support n) hZI (ae_of_all _ fun _ => sq_nonneg _)
  obtain ⟨hC₂,hC₂'⟩ := common_occupation_band_integral_ae hs hc hcc hT hTU (round_support n) hG (ae_of_all _ fun _ => sq_nonneg _)
  obtain ⟨hC₃,hC₃'⟩ := common_occupation_band_integral_ae hs hc hcc hT hTU pair.2.2.1.2.1 hEi hE₀
  have hZeq : (∫ x, hsSq (componentCorrected O y x) ∂μ) = ‖Z‖^2 := by
    rw [hilbert_Lp_normSq]
    exact integral_congr_ae (hZ.symm.mono fun x hx => congrArg (fun q : TensorCoordinates n => ‖q‖^2) hx)
  have hGeq : (∫ x, ‖roundH2Gradient y x‖^2 ∂μ) = ‖roundH2Gradient y‖^2 :=
    (hilbert_Lp_normSq _).symm
  have hWt : Integrable (fun t => s^2*t*C₂ t) ν := by
    have hm : AEStronglyMeasurable (fun t : ℝ => s^2*t) ν := (continuous_const.mul continuous_id).aestronglyMeasurable
    have hM : ∀ᵐ t : ℝ ∂ν, ‖s^2*t‖ ≤ s^2*T := (Comparison.ae_time T).mono fun t ht => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) ht.1.le)]
      exact mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)
    exact hC₂.bdd_mul hm hM
  have hC₁I : Integrable C₁ ν := hC₁
  have hC₃I : Integrable C₃ ν := hC₃
  refine ⟨(hC₁I.add hWt).add (hC₃I.const_mul _),?_⟩
  have hLe : (∫ t,s^2*t*C₂ t ∂ν) ≤ s^2*T*∫ t,C₂ t ∂ν := by
    rw [← integral_const_mul]
    apply integral_mono_ae hWt (hC₂.const_mul _)
    filter_upwards [Comparison.ae_time T] with t ht
    have hN : 0 ≤ C₂ t := integral_nonneg fun _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)) hN
  change (∫ t,C₁ t+s^2*t*C₂ t+s*C₃ t ∂ν) ≤ _
  have hAdd₁ := integral_add hC₁I hWt
  have hAdd₂ := integral_add (hC₁I.add hWt) (hC₃I.const_mul s)
  change (∫ t,C₁ t+s^2*t*C₂ t+s*C₃ t ∂ν) = _ at hAdd₂
  rw [hAdd₂]
  change (∫ t,C₁ t+s^2*t*C₂ t ∂ν) + (∫ t,s*C₃ t ∂ν) ≤ _
  rw [hAdd₁,integral_const_mul]
  have hB₁ := hC₁'
  have hB₂ := hC₂'
  change (∫ t,C₁ t ∂ν) ≤ commonBandLength c C*∫ x,hsSq (componentCorrected O y x) ∂μ at hB₁
  change (∫ t,C₂ t ∂ν) ≤ commonBandLength c C*∫ x,‖roundH2Gradient y x‖^2 ∂μ at hB₂
  rw [hZeq] at hB₁
  rw [hGeq] at hB₂
  have h₂ := hLe.trans (mul_le_mul_of_nonneg_left hB₂ (mul_nonneg (sq_nonneg _) hT.le))
  have h₃ := mul_le_mul_of_nonneg_left hC₃' hs.le
  exact (add_le_add (add_le_add hB₁ h₂) h₃).trans_eq (by ring)

theorem common_dyadic_bandLength (j : ℤ) :
    commonBandLength ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) = commonBandLength 1 64 := by
  have hRatio : (2:ℝ)^(j+3)/(2:ℝ)^(j-3) = 64 := by
    rw [← zpow_sub₀ (by norm_num),show (j+3)-(j-3) = (6:ℤ) by omega]
    norm_num
  unfold commonBandLength
  rw [mul_div_assoc,hRatio]
  ring_nf

theorem common_dyadic_band_log_integral (hs : 0 < s) (hT : 0 < T) (hTU : 2*T ≤ S.U)
    {μ : Measure (Amb n)} [SFinite μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {f : Amb n → ℝ} (hfi : Integrable f μ) (hfN : 0 ≤ᵐ[μ] f) (j : ℤ) :
    let ν := volume.restrict {r | Real.exp r ≤ T}
    let F r := ∫ x in centralBand ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) s S.scale (Real.exp r),f x ∂μ
    Integrable F ν ∧ (∫ r,F r ∂ν) ≤ commonBandLength 1 64 * ∫ x,f x ∂μ := by
  let c := (2:ℝ)^(j-3)
  let C := (2:ℝ)^(j+3)
  have hc : 0 < c := zpow_pos (by norm_num) _
  have hcc : c ≤ C := zpow_right_mono₀ (by norm_num) (by omega)
  obtain ⟨hI,hB⟩ := common_occupation_band_integral_ae hs hc hcc hT hTU hμ hfi hfN
  exact ⟨(Components.time_integrable hT _).mp hI,
    by simpa only [c,C,common_dyadic_bandLength,Components.time_integral hT] using hB⟩

theorem actual_common_dyadic_component_time (hs : 0 < s) (hT : 0 < T) (hTU : 2*T ≤ S.U)
    (y : ι → RoundDomain n) (i : ι)
    (hEq : weightedH2Value p (S.component i).q = weightedH2X p pair.1.continuous s (y i)) (j : ℤ) :
    let ν := volume.restrict {r | Real.exp r ≤ T}
    let J r := commonComponentBandCurlBudget S ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) y i (Real.exp r)
    Integrable J ν ∧ (∫ r,J r ∂ν) ≤ commonBandLength 1 64 * commonComponentGlobalCurlBudget S T y i := by
  let c := (2:ℝ)^(j-3)
  let C := (2:ℝ)^(j+3)
  have hc : 0 < c := zpow_pos (by norm_num) _
  have hcc : c ≤ C := zpow_right_mono₀ (by norm_num) (by omega)
  obtain ⟨hI,hB⟩ := actual_common_occupation_curl_component_time hs hc hcc hT hTU (S.component i) (y i) hEq
  exact ⟨(Components.time_integrable hT _).mp hI,
    by simpa only [c,C,common_dyadic_bandLength,Components.time_integral hT,
      commonComponentBandCurlBudget,commonComponentGlobalCurlBudget] using hB⟩

end YauGap.Geometry
