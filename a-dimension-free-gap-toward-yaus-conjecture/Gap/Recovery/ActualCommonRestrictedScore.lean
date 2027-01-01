module

public import Gap.Recovery.CommonMajorantBandHeat
public import Gap.Recovery.CommonScoreInputCutoff
public import Gap.Recovery.RestrictedScoreSquare
public import Gap.Recovery.CommonScoreSourceUpper
public import Gap.Recovery.CommonScoreWeakProduct
public import Gap.Recovery.WeakRestrictedScoreIntegral

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Metric Geometry Moving Selection Endpoint Heat
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

private theorem density_restrict_eq_indicator {μ : Measure (Amb n)} [SFinite μ]
    {B : Set (Amb n)} (hB : MeasurableSet B) (F : Amb n → ℝ) :
    (μ.withDensity fun x => ENNReal.ofReal (F x)).restrict B =
      μ.withDensity (fun x => ENNReal.ofReal (B.indicator F x)) := by
  rw [restrict_withDensity hB,← withDensity_indicator hB]
  congr 1
  funext x
  by_cases hx : x ∈ B <;> simp [hx]

private theorem restricted_source_heat_eq {τ : Measure (Amb n)} [SFinite τ] {F : Amb n → ℝ}
    (hF : Integrable F τ) (hp : 0 ≤ᵐ[τ] F) {B : Set (Amb n)} (hB : MeasurableSet B)
    (r : ℝ) (x : Amb n) :
    measureHeat ((τ.withDensity fun y => ENNReal.ofReal (F y)).restrict B) r x =
      stressHeatApply τ (B.indicator F) r x := by
  rw [density_restrict_eq_indicator hB]
  exact measureHeat_withDensity_real (hF.indicator hB).aemeasurable (hp.mono fun y hy => by
    by_cases hb : y ∈ B
    · rw [indicator_of_mem hb]
      exact hy
    · rw [indicator_of_notMem hb]
      exact le_rfl) r x

set_option maxHeartbeats 4500000 in
/-- The actual restricted normal score has the common spatial Gaussian
decay on every positive dyadic heat-time interval. The constant is chosen
before the dimension, weights, scale, and fractional heat time. -/
theorem actual_common_restricted_normalScore {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (S : CommonPhysicalSources hn p pair s ι), 0 < s →
      ∀ {t : ℝ}, 0 < t → 2*t ≤ S.U →
      (C*Real.exp 2)*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1 →
      ∀ {a : ℝ}, 0 < a → 2*a ≤ t → ∀ {x : Amb n}, ‖x‖ = Real.sqrt n →
      let B := centralBand c C s S.scale t
      let d := logBandDistance (Real.log ((c/Real.exp 2)*s)) (Real.log ((C*Real.exp 2)*s))
        (Real.log (S.scale t x))
      (∫ r in a..2*a, ∫ y,normalHeatScore A r x y ∂S.law.restrict B) ≤
        K*(s/t)*(t/a)^(51/100 : ℝ)*Real.exp (-(d^2/245760000)) := by
  obtain ⟨D,hD,hCut⟩ := common_score_input_cutoff hc hcc
  obtain ⟨E,hE,hSquare⟩ := smooth_restricted_score_square hD
  let c₁ := c/Real.exp 2
  let C₁ := C*Real.exp 2
  let Cw := 24*C₁*Real.exp 1935000
  let Cq := 384*C₁*Real.exp 1935000
  let Kc := 1/400+(7/3)*E
  let K := (3/2)*Cw+Kc*Cw+Cq
  have hC := hc.trans_le hcc
  have hc₁ : 0 < c₁ := by unfold c₁; positivity
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  have hcc₁ : c₁ ≤ C₁ := by
    have he : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    exact (div_le_self hc.le he).trans (hcc.trans (le_mul_of_one_le_right hC.le he))
  have hCw : 0 < Cw := by unfold Cw; positivity
  have hCq : 0 ≤ Cq := by unfold Cq; positivity
  have hKc : 0 ≤ Kc := by unfold Kc; positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro n hn ρ A p pair s ι S hs t ht htU hsmall a ha hat x hx
  let τ := weighted ρ
  let _ : IsProbabilityMeasure τ := pair.2.2.1.1
  let B := centralBand c C s S.scale t
  let B₁ := centralBand c₁ C₁ s S.scale t
  let d := logBandDistance (Real.log (c₁*s)) (Real.log (C₁*s)) (Real.log (S.scale t x))
  let b := Real.exp (-(d^2/245760000))
  let W := S.weight
  let F := commonFixedScoreMajorant S
  let w := B.indicator W
  let w₁ := B₁.indicator W
  let F₁ := B₁.indicator F
  let Q₀ := Cw*(s/t)*(t/a)^(51/100 : ℝ)*b
  let Q₁ := (Kc*Cw+Cq)*(s/t)*(t/a)^(51/100 : ℝ)*b
  have hQ₀ : 0 ≤ Q₀ := by unfold Q₀ b; positivity
  have htU' : t ≤ S.U := by linarith only [ht,htU]
  have hv : Continuous (S.scale t) := (S.spatial hs ht htU' hx).2.2.1.continuous
  have hB : MeasurableSet B := hv.measurable measurableSet_Icc
  have hB₁ : MeasurableSet B₁ := hv.measurable measurableSet_Icc
  obtain ⟨f,hf,hData⟩ := hCut hn S hs ht htU
  have hBox y hy := (hData y hy).1
  have hLap y hy := (hData y hy).2.2.2
  obtain ⟨χ,hχ,hX⟩ := hSquare hn (A := A) ht hf hBox hLap
  let w₂ := fun x => W x*χ x
  let C₂ := commonRestrictedScoreSource S χ
  have hX₀ (y : Amb n) (hy : ‖y‖ = Real.sqrt n) := hX y hy (pair.2.2.2 y hy).2.1
  have hSupport (y : Amb n) (hy : ‖y‖ = Real.sqrt n) (hyB : y ∉ B₁) :
      χ y = 0 ∧ gradS χ y = 0 ∧ Lop A χ y = 0 :=
    (hX₀ y hy).2.2.1 ((hData y hy).2.2.1 hyB)
  have hWi := commonWeight_integrable S hs.le
  obtain ⟨M,hM,hFi,_⟩ := commonFixedScoreMajorant_bounded S
  have hW₀ (y : Amb n) : 0 ≤ W y := (S.weight_bounded hs.le).1 y
  have hw₂m : AEStronglyMeasurable w₂ τ := hWi.aestronglyMeasurable.mul hχ.continuous.aestronglyMeasurable
  have hFw₂ : MemLp w₂ 2 τ := by
    refine MemLp.of_bound hw₂m (∑ i ∈ S.indices,S.c i*(S.component i).M^4) ?_
    filter_upwards [(S.weight_bounded hs.le).2.2,pair.2.2.1.2.1] with y hy hyS
    obtain ⟨hχp,hχb⟩ := (hX₀ y hyS).1
    change ‖W y*χ y‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hW₀ y) hχp)]
    exact (mul_le_of_le_one_right (hW₀ y) hχb).trans hy
  have hBdom : ∀ᵐ y ∂τ, 0 ≤ w y ∧ w y ≤ w₂ y := by
    filter_upwards [pair.2.2.1.2.1] with y hy
    by_cases hb : y ∈ B
    · have hE := (hX₀ y hy).2.1 ((hData y hy).2.1 hb)
      change 0 ≤ B.indicator W y ∧ B.indicator W y ≤ W y*χ y
      rw [indicator_of_mem hb,hE,mul_one]
      exact ⟨hW₀ y,le_rfl⟩
    · change 0 ≤ B.indicator W y ∧ B.indicator W y ≤ W y*χ y
      rw [indicator_of_notMem hb]
      exact ⟨le_rfl,mul_nonneg (hW₀ y) (hX₀ y hy).1.1⟩
  have hwDom₁ : ∀ᵐ y ∂τ,w₂ y ≤ w₁ y := by
    filter_upwards [pair.2.2.1.2.1] with y hy
    change W y*χ y ≤ B₁.indicator W y
    by_cases hb : y ∈ B₁
    · rw [indicator_of_mem hb]
      exact mul_le_of_le_one_right (hW₀ y) (hX₀ y hy).1.2
    · rw [indicator_of_notMem hb,(hSupport y hy hb).1,mul_zero]
  have hC₂i := common_restricted_score_source_integrable S hs.le hχ
  have hC₂ (r : ℝ) (hr : 0 < r) :=
    common_restricted_score_source_upper S (div_nonneg hE ht.le) hr (B := B₁)
      (fun y hy => ⟨(hX₀ y hy).1.1,(hX₀ y hy).1.2,(hX₀ y hy).2.2.2.1,(hX₀ y hy).2.2.2.2⟩) hSupport
  have hwHeat (r : ℝ) (hr : r ∈ Ioc 0 t) :
      stressHeatApply τ w₁ r x ≤ Cw*(s/t)*(t/r)^(51/100 : ℝ)*b := by
    rw [← restricted_source_heat_eq hWi (ae_of_all _ hW₀) hB₁]
    exact S.restricted_band_heat hs hc₁ hcc₁ ht htU hsmall hr hx
  have hFHeat (r : ℝ) (hr : r ∈ Ioc 0 t) :
      stressHeatApply τ F₁ r x ≤ Cq*(s/t)/t^4*(t/r)^(451/100 : ℝ)*b := by
    rw [← restricted_source_heat_eq hFi (ae_of_all _ (commonFixedScoreMajorant_nonneg S)) hB₁]
    exact commonFixedScoreMajorant_restricted_heat S hs hc₁ hcc₁ ht htU hsmall hr hx
  have hrIn (r : ℝ) (hr : r ∈ Icc a (2*a)) : r ∈ Ioc 0 t := ⟨ha.trans_le hr.1,hr.2.trans hat⟩
  have hRatio (r : ℝ) (hr : r ∈ Icc a (2*a)) : (t/r)^(51/100 : ℝ) ≤ (t/a)^(51/100 : ℝ) :=
    Real.rpow_le_rpow (div_nonneg ht.le (ha.trans_le hr.1).le)
      (div_le_div_of_nonneg_left ht.le ha hr.1) (by norm_num)
  have hwQ (r : ℝ) (hr : r ∈ Icc a (2*a)) : stressHeatApply τ w₁ r x ≤ Q₀ :=
    (hwHeat r (hrIn r hr)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hRatio r hr) (by positivity)) (Real.exp_pos _).le)
  have hWQ (r : ℝ) (hr : r ∈ Icc a (2*a)) : stressHeatApply τ w₂ r x ≤ Q₀ :=
    (stressHeatApply_mono hn (ha.trans_le hr.1) hx pair.2.2.1.2.1 (hFw₂.integrable (by norm_num))
      (hWi.indicator hB₁) hwDom₁).trans (hwQ r hr)
  have hCur (r : ℝ) (hr : r ∈ Icc a (2*a)) :
      (∫ y,Lop A (kernel n r x) y*w₂ y ∂τ) ≤ Q₁/a := by
    have hp := hrIn r hr
    let κ := 1/(400*r)+(7/3)*(E/t)
    let H := fun y => κ*w₁ y+r^3*F₁ y
    have hI : Integrable H τ := (hWi.indicator hB₁ |>.const_mul κ).add (hFi.indicator hB₁ |>.const_mul (r^3))
    have hMono : ∀ᵐ y ∂τ, C₂ y ≤ H y := (hC₂ r hp.1).mono fun y hy => by
      refine hy.trans_eq ?_
      by_cases hb : y ∈ B₁ <;> simp [hb,H,w₁,F₁,κ,W,F]
    have hP := stressHeatApply_mono hn hp.1 hx pair.2.2.1.2.1 hC₂i hI hMono
    have hTest := common_score_weak_product S hs.le hχ (kernel_slice hn hp.1 x)
    change _ = stressHeatApply τ C₂ r x at hTest
    rw [hTest]
    refine hP.trans ?_
    have hH : H = κ • w₁+r^3 • F₁ := rfl
    have hi₁ : Integrable (κ • w₁) τ := (hWi.indicator hB₁).const_mul κ
    have hi₂ : Integrable (r^3 • F₁) τ := (hFi.indicator hB₁).const_mul (r^3)
    rw [hH,stressHeatApply_add hn hp.1 pair.2.2.1.2.1 hi₁ hi₂,stressHeatApply_smul,stressHeatApply_smul]
    have hκ : 0 ≤ κ := by unfold κ; have hr₀ := hp.1; positivity
    have hκa : κ ≤ Kc/a := by
      unfold κ Kc
      rw [add_div,show (1/400:ℝ)/a = 1/(400*a) by ring,show (7/3*E)/a = (7/3:ℝ)*(E/a) by ring]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hE ha (hr.1.trans hp.2)) (by norm_num))
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hr.1 (by norm_num))
    have hFbound := mul_le_mul_of_nonneg_left (hFHeat r hp) (pow_nonneg hp.1.le 3)
    have hFR : r^3*(Cq*(s/t)/t^4*(t/r)^(451/100 : ℝ)*b) =
        Cq*(s/t)*(t/r)^(51/100 : ℝ)*b/r := by
      rw [show (451/100:ℝ) = 51/100+4 by norm_num,Real.rpow_add (div_pos ht hp.1),
        show (4:ℝ) = ((4:ℕ):ℝ) from rfl,Real.rpow_natCast,div_pow]
      field_simp
    rw [hFR] at hFbound
    have hFRA : Cq*(s/t)*(t/r)^(51/100 : ℝ)*b/r ≤ Cq*(s/t)*(t/a)^(51/100 : ℝ)*b/a := by
      have hNum : Cq*(s/t)*(t/r)^(51/100 : ℝ)*b ≤ Cq*(s/t)*(t/a)^(51/100 : ℝ)*b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRatio r hr) (by positivity)) (Real.exp_pos _).le
      exact (div_le_div_of_nonneg_right hNum hp.1.le).trans
        (div_le_div_of_nonneg_left (by positivity) ha hr.1)
    have hFirst := (mul_le_mul_of_nonneg_left (hwQ r hr) hκ).trans
      (mul_le_mul_of_nonneg_right hκa hQ₀)
    refine (add_le_add hFirst (hFbound.trans hFRA)).trans_eq ?_
    unfold Q₀ Q₁
    ring
  have hSharp := actual_weak_normalScore_band hn pair hFw₂ (hWi.indicator hB) hBdom hx ha hQ₀ hWQ hCur
  have hLaw : S.law.restrict B = τ.withDensity (fun y => ENNReal.ofReal (w y)) :=
    density_restrict_eq_indicator hB W
  have hnEq (r : ℝ) : (∫ y,normalHeatScore A r x y ∂S.law.restrict B) =
      ∫ y,normalHeatScore A r x y*w y ∂τ := by
    rw [hLaw,integral_withDensity_eq_integral_toReal_smul₀ ((hWi.indicator hB).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hBdom] with y hy
    rw [ENNReal.toReal_ofReal hy.1,smul_eq_mul,mul_comm]
  change (∫ r in a..2*a, ∫ y,normalHeatScore A r x y ∂S.law.restrict B) ≤
    K*(s/t)*(t/a)^(51/100 : ℝ)*b
  simp_rw [hnEq]
  exact hSharp.trans_eq (by unfold Q₀ Q₁ K; ring)

end YauGap.Recovery
