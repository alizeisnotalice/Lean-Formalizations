module

public import Gap.Geometry.CommonSquareCutoffFisher

/-! # The common square-cutoff Fisher integral and its two physical inputs -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

def commonFisherBase (S : CommonPhysicalSources hn p pair s ι) (x : Amb n) : ℝ :=
  S.weight x+⟪A x (Transport.commonGradient S x),Transport.commonGradient S x⟫_ℝ/S.weight x

def commonCutoffRootCost (S : CommonPhysicalSources hn p pair s ι) (D : Amb n → Amb n) (x : Amb n) : ℝ :=
  S.weight x*⟪A x (D x),D x⟫_ℝ

def commonCutoffFisher (S : CommonPhysicalSources hn p pair s ι)
    (a : Amb n → ℝ) (D : Amb n → Amb n) (x : Amb n) : ℝ :=
  let d := a x^2 • Transport.commonGradient S x+S.weight x • ((2*a x) • D x)
  S.weight x*a x^2+⟪A x d,d⟫_ℝ/(S.weight x*a x^2)

theorem common_cutoffFisher_pointwise (B : Transport.Range S c C T)
    {a : Amb n → ℝ} {D : Amb n → Amb n} {t : ℝ}
    (ha : ∀ᵐ x ∂weighted ρ, |a x| ≤ 1)
    (hS : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → a x = 0 ∧ D x = 0) :
    ∀ᵐ x ∂weighted ρ, commonCutoffFisher S a D x ≤
      2*(centralBand c C s S.scale t).indicator (commonFisherBase S) x+8*commonCutoffRootCost S D x := by
  filter_upwards [ha,hS,pair.2.2.1.2.1] with x hx hxS hrad
  have hA := (pair.2.2.2 x hrad).2.1.2.2.1
  have hW := (S.weight_bounded B.hs.le).1 x
  by_cases hxB : x ∈ centralBand c C s S.scale t
  · have hA₂ : a x^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [Set.indicator_of_mem hxB]
    have hD := square_cutoff_fisher hA hW hx (Transport.commonGradient S x) (D x)
    unfold commonCutoffFisher commonFisherBase commonCutoffRootCost
    linarith only [hD,(mul_le_of_le_one_right hW hA₂),hW]
  · obtain ⟨hv,hd⟩ := hxS hxB
    simp [commonCutoffFisher,commonCutoffRootCost,hv,hd,Set.indicator_of_notMem hxB]

theorem commonFisherBase_aemeasurable (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s) :
    AEMeasurable (commonFisherBase S) (weighted ρ) := by
  have hw := (S.weight_bounded hs.le).2.1.aemeasurable
  have hg := Transport.commonGradient_measurable S
  have ha := pair.2.1.continuous.aestronglyMeasurable (μ := weighted ρ)
  unfold commonFisherBase
  have he : Continuous (fun q : End n × Amb n => q.1 q.2) := continuous_fst.clm_apply continuous_snd
  exact hw.add (((he.comp_aestronglyMeasurable (ha.prodMk hg)).inner hg).aemeasurable.div hw)

set_option maxHeartbeats 1000000 in
theorem common_square_cutoff_fisher_time (B : Transport.Range S c C T)
    (a : ℝ → Amb n → ℝ) (D : ℝ → Amb n → Amb n)
    (ha : ∀ᵐ t ∂logTime T, ∀ᵐ x ∂weighted ρ, |a t x| ≤ 1)
    (hS : ∀ᵐ t ∂logTime T, ∀ᵐ x ∂weighted ρ,
      x ∉ centralBand c C s S.scale t → a t x = 0 ∧ D t x = 0) :
    (∫⁻ t,∫⁻ x, ENNReal.ofReal (commonCutoffFisher S (a t) (D t) x) ∂weighted ρ ∂logTime T) ≤
      2*ENNReal.ofReal (commonBandLength c C)*
        (∫⁻ x,ENNReal.ofReal (commonFisherBase S x) ∂weighted ρ) +
      8*(∫⁻ t,∫⁻ x,ENNReal.ofReal (commonCutoffRootCost S (D t) x) ∂weighted ρ ∂logTime T) := by
  let μ := weighted ρ
  let ν := logTime T
  let V x := ENNReal.ofReal (commonFisherBase S x)
  let R t x := ENNReal.ofReal (commonCutoffRootCost S (D t) x)
  let M t := ∫⁻ x in centralBand c C s S.scale t, V x ∂μ
  let E t := ∫⁻ x,R t x ∂μ
  have : IsProbabilityMeasure μ := pair.2.2.1.1
  have hV : AEMeasurable V μ := (commonFisherBase_aemeasurable S B.hs).ennreal_ofReal
  have hM : Measurable M := common_fixed_band_lintegral_measurable B hV
  have hPoint : ∀ᵐ t ∂ν,
      (∫⁻ x, ENNReal.ofReal (commonCutoffFisher S (a t) (D t) x) ∂μ) ≤ 2*M t+8*E t := by
    filter_upwards [ha,hS] with t hat hSt
    let U := centralBand c C s S.scale t
    have hU : MeasurableSet U := Transport.band_measurable S B.hs.le c C t
    have hVt : AEMeasurable (U.indicator V) μ := hV.indicator hU
    have h : (∫⁻ x, ENNReal.ofReal (commonCutoffFisher S (a t) (D t) x) ∂μ) ≤
        ∫⁻ x, 2*U.indicator V x+8*R t x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [common_cutoffFisher_pointwise B hat hSt,pair.2.2.1.2.1] with x hx hr
      have hA := (pair.2.2.2 x hr).2.1.2.2.1
      have hV₀ : 0 ≤ U.indicator (commonFisherBase S) x := by
        by_cases he : x ∈ U
        · rw [Set.indicator_of_mem he]
          exact add_nonneg ((S.weight_bounded B.hs.le).1 x)
            (div_nonneg (hA _) ((S.weight_bounded B.hs.le).1 x))
        · rw [Set.indicator_of_notMem he]
      have hR₀ : 0 ≤ commonCutoffRootCost S (D t) x :=
        mul_nonneg ((S.weight_bounded B.hs.le).1 x) (hA _)
      have hI : ENNReal.ofReal (U.indicator (commonFisherBase S) x) = U.indicator V x := by
        by_cases he : x ∈ U
        · rw [Set.indicator_of_mem he,Set.indicator_of_mem he]
        · simp [Set.indicator_of_notMem he]
      have hp := ENNReal.ofReal_le_ofReal hx
      rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hV₀) (mul_nonneg (by norm_num) hR₀),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),hI] at hp
      simpa only [ENNReal.ofReal_ofNat] using hp
    rw [lintegral_add_left' (hVt.const_mul _),lintegral_const_mul'' _ hVt,lintegral_indicator hU,
      lintegral_const_mul' _ _ (by norm_num)] at h
    exact h
  have hInt := lintegral_mono_ae hPoint
  have h2 : Measurable (fun t => (2 : ℝ≥0∞)*M t) := measurable_const.mul hM
  rw [lintegral_add_left h2,lintegral_const_mul _ hM,
    lintegral_const_mul' _ _ (by norm_num)] at hInt
  have hMbound := common_fixed_band_time_lintegral B pair.2.2.1.2.1 hV
  calc
    _ ≤ 2*(∫⁻ t,M t ∂ν)+8*(∫⁻ t,E t ∂ν) := hInt
    _ ≤ _ := by
      rw [mul_assoc (2 : ℝ≥0∞)]
      exact add_le_add (mul_le_mul_right hMbound _) le_rfl

end YauGap.Geometry
