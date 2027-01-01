module

public import Gap.Geometry.CommonScaleFisherM10

/-! # Identifying the density formula for the common gradient budget with the original law -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

def commonScaleGradientBudget (_B : Transport.Range S c C T) : ℝ≥0∞ :=
  ∫⁻ t,∫⁻ x in centralBand c C s S.scale t, ENNReal.ofReal (commonScaleGradientEnergy S t x)
    ∂weighted ρ ∂logTime T

def commonNormalizedScaleStressEnergy (S : CommonPhysicalSources hn p pair s ι)
    (t : ℝ) (x : Amb n) : ℝ :=
  let v := s⁻¹ • gradS (S.scale t) x
  ⟪A x v,v⟫_ℝ

set_option maxHeartbeats 1000000 in
theorem common_scale_gradient_budget_law (B : Transport.Range S c C T) :
    commonScaleGradientBudget B = ∫⁻ t,∫⁻ x in centralBand c C s S.scale t,
      ENNReal.ofReal (commonNormalizedScaleStressEnergy S t x) ∂S.law ∂logTime T := by
  unfold commonScaleGradientBudget
  apply lintegral_congr_ae
  filter_upwards [Comparison.ae_time T] with t ht
  let U := centralBand c C s S.scale t
  let τ := weighted ρ
  let F x := ENNReal.ofReal (commonNormalizedScaleStressEnergy S t x)
  have hU : MeasurableSet U := Transport.band_measurable S B.hs.le c C t
  have htU : t ∈ Ioc 0 S.U := ⟨ht.1,by linarith only [ht.1,(B.time ht).1]⟩
  have hg₀ : Measurable (fun x : Amb n => gradS (S.scale t) x) := by
    have h := (common_scale_gradient_borel S B.hs).comp
      (measurable_const.prodMk measurable_id : Measurable (fun x : Amb n => (t,x)))
    change Measurable (fun x => if t ∈ Ioc 0 S.U then gradS (S.scale t) x else 0) at h
    simpa only [ite_eq_left htU] using h
  have hg := hg₀.const_smul s⁻¹
  have hA : Continuous (fun q : Amb n × Amb n => A q.1 q.2) :=
    (pair.2.1.continuous.comp continuous_fst).clm_apply continuous_snd
  have hF : Measurable F := ((hA.measurable.comp (measurable_id.prodMk hg)).inner hg).ennreal_ofReal
  have hW := (S.weight_bounded B.hs.le).2.1.aemeasurable.ennreal_ofReal
  change _ = ∫⁻ x in U,F x ∂τ.withDensity (fun x => ENNReal.ofReal (S.weight x))
  rw [setLIntegral_withDensity_eq_lintegral_mul₀' hW hF.aemeasurable hU]
  apply lintegral_congr_ae
  exact ae_of_all _ fun x => ENNReal.ofReal_mul ((S.weight_bounded B.hs.le).1 x)

end YauGap.Geometry
