module

public import Gap.Moving.ActualLogScale
public import Gap.Moving.ActualScaleSmoothApprox
public import Gap.Moving.SmoothLogApprox
public import Gap.Moving.ScalarHeatTail
public import Gap.Moving.RoundTransition

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat

/-- Actual one-step Gaussian tail for the logarithmic moving scale. -/
theorem actual_log_scale_displacement {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t h B : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) (hh : 0 < h)
    (hB : 120000*h/t ≤ B) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
    let g := Real.log ∘ v
    (∫ y in {y | B < |g y-g x|}, kernel n h x y ∂round n) ≤
      2*Real.exp (-(B^2*t)/(1920000*h)) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
  let g := Real.log ∘ v
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hxS : x ∈ S := by simpa only [S,mem_sphere,dist_zero_right] using hx
  have htU' : t ≤ ε^2/32 := by linarith only [ht,htU]
  have hSp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :=
    actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU' hy
  have hv : Continuous v := (hSp x hx).2.2.1.continuous
  obtain ⟨y₀,hy₀,hmin⟩ := (isCompact_sphere (0 : Amb n) _).exists_isMinOn
    ⟨x,hxS⟩ hv.continuousOn
  let m := v y₀
  have hm : 0 < m := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU
    (show ‖y₀‖ = Real.sqrt n by simpa only [S,mem_sphere,dist_zero_right] using hy₀)).1
  have hmp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : m ≤ v y := hmin
    (by simpa only [S,mem_sphere,dist_zero_right] using hy)
  have hB₀ : 0 < B := (show 0 < (120000:ℝ)*h/t by positivity).trans_le hB
  obtain ⟨G,hG,hGjet⟩ := exists_smooth_log_approx hn ht hm (v := v) hmp
    (fun y hy => (hSp y hy).1) (fun y hy => (hSp y hy).2.1)
    (fun d hd => actual_scale_smooth_approx hn p pair (b := b) hs hε hM u q hq hu ht htU' hd)
    (show 0 < B/4 by positivity)
  let A₀ := {y : Amb n | B < |g y-g x|}
  let A₁ := {y : Amb n | B/2 ≤ G y-G x}
  let A₂ := {y : Amb n | B/2 ≤ -G y-(-G x)}
  let μ := roundTransition n h x
  let : IsProbabilityMeasure μ := roundTransition_probability hn hh hx
  have hA₀ : MeasurableSet A₀ := by
    have hcg : Measurable g := Real.measurable_log.comp hv.measurable
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hcg.sub measurable_const))
  have hA₁ : MeasurableSet A₁ := measurableSet_le measurable_const (hG.continuous.measurable.sub measurable_const)
  have hA₂ : MeasurableSet A₂ := measurableSet_le measurable_const (hG.continuous.measurable.neg.sub measurable_const)
  have hSub : ∀ᵐ y ∂μ, y ∈ A₀ → y ∈ A₁ ∪ A₂ := by
    filter_upwards [roundTransition_support n h x] with y hy hyA
    change B < |g y-g x| at hyA
    have hT := abs_add_le (G y-G x) ((g y-G y)-(g x-G x))
    rw [show (G y-G x)+((g y-G y)-(g x-G x)) = g y-g x by ring] at hT
    have hT' := abs_sub (g y-G y) (g x-G x)
    have hyD := (hGjet y hy).1
    have hxD := (hGjet x hx).1
    change |g y-G y| ≤ B/4 at hyD
    change |g x-G x| ≤ B/4 at hxD
    have ht' : B/2 ≤ |G y-G x| := by linarith only [hT,hT',hyA,hyD,hxD]
    rcases le_total 0 (G y-G x) with he | he
    · rw [abs_of_nonneg he] at ht'
      exact Or.inl ht'
    · rw [abs_of_nonpos he] at ht'
      exact Or.inr (by change B/2 ≤ -G y-(-G x); linarith only [ht'])
  have hT₁ := round_heat_oneSided_tail hn hG (D := 30000) (by norm_num) ht hh hx
    (show 2*((30000 : ℝ)/t)*h ≤ B/2 by
      rw [show 2*((30000 : ℝ)/t)*h = (120000*h/t)/2 by ring]
      exact div_le_div_of_nonneg_right hB (by norm_num))
    (fun y hy => (hGjet y hy).2.1) (fun y hy => (hGjet y hy).2.2)
  have hNeg : ContDiff ℝ ∞ (-G) := hG.neg
  have hNeg₁ : ∀ y, ‖y‖ = Real.sqrt n → ‖gradS (-G) y‖^2 ≤ 30000/t := by
    intro y hy
    rw [show -G = (-1 : ℝ) • G by simp,congrFun (gradS_smul _ hG) y,Pi.smul_apply,neg_one_smul,norm_neg]
    exact (hGjet y hy).2.1
  have hNeg₂ : ∀ y, ‖y‖ = Real.sqrt n → |lapS (-G) y| ≤ 30000/t := by
    intro y hy
    rw [show -G = (-1 : ℝ) • G by simp,congrFun (lapS_smul _ hG) y,Pi.smul_apply,
      neg_one_smul,abs_neg]
    exact (hGjet y hy).2.2
  have hT₂ := round_heat_oneSided_tail hn hNeg (D := 30000) (by norm_num) ht hh hx
    (show 2*((30000 : ℝ)/t)*h ≤ B/2 by
      rw [show 2*((30000 : ℝ)/t)*h = (120000*h/t)/2 by ring]
      exact div_le_div_of_nonneg_right hB (by norm_num)) hNeg₁ hNeg₂
  have he : -((B/2)^2*t)/(16*30000*h) = -(B^2*t)/(1920000*h) := by ring
  rw [he] at hT₁ hT₂
  change (∫ y in A₀, kernel n h x y ∂round n) ≤ _
  rw [← roundTransition_real_apply hn hh hx hA₀]
  have hμA : μ A₀ ≤ μ A₁+μ A₂ := (measure_mono_ae hSub).trans (measure_union_le _ _)
  have hfin : μ A₁+μ A₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩
  have hhμ := ENNReal.toReal_mono hfin hμA
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    roundTransition_real_apply hn hh hx hA₁,roundTransition_real_apply hn hh hx hA₂] at hhμ
  change (∫ y in A₁, kernel n h x y ∂round n) ≤ _ at hT₁
  change (∫ y in A₂, kernel n h x y ∂round n) ≤ _ at hT₂
  exact hhμ.trans ((add_le_add hT₁ hT₂).trans_eq (by ring))

end YauGap.Moving
