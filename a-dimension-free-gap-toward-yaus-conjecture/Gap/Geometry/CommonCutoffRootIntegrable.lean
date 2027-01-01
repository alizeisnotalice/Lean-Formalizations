module

public import Gap.Geometry.CommonScaleFisherM10
public import Gap.Angular.CentralDerivativeSource

/-! # Measurability and integrability of the actual common cutoff derivative cost -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1100000 in
theorem common_cutoff_root_energy_integrable (B : Transport.Range S c C T)
    (H : ℝ → Amb n → ℝ) (D : ℝ → Amb n → Amb n)
    (hm : Measurable (Function.uncurry D)) (hH : ∀ t ∈ Ioc 0 T, VolumeHOne (H t) (D t))
    (hFin : (∫⁻ t,∫⁻ x in centralBand c C s S.scale t,
      ENNReal.ofReal (commonCutoffRootCost S (D t) x) ∂weighted ρ ∂logTime T) < ⊤) :
    Integrable (fun t => ∫ x in centralBand c C s S.scale t,
      commonCutoffRootCost S (D t) x ∂weighted ρ) (logTime T) := by
  let τ := weighted ρ
  let ν := logTime T
  let F t x := commonCutoffRootCost S (D t) x
  let E t := ∫ x in centralBand c C s S.scale t,F t x ∂τ
  let U := {q : ℝ × Amb n | q.2 ∈ centralBand c C s S.scale q.1}
  have : IsProbabilityMeasure τ := pair.2.2.1.1
  have hV := S.scale_joint_measurable B.hs.le
  have hU : MeasurableSet U := (measurableSet_le measurable_const hV).inter (measurableSet_le hV measurable_const)
  have hW := (S.weight_bounded B.hs.le).2.1
  have hWm : AEStronglyMeasurable (fun q : ℝ × Amb n => S.weight q.2) (ν.prod τ) :=
    hW.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hAd : Continuous (fun q : Amb n × Amb n => A q.1 q.2) :=
    (pair.2.1.continuous.comp continuous_fst).clm_apply continuous_snd
  have hDA : Measurable (fun q : ℝ × Amb n => A q.2 (D q.1 q.2)) :=
    hAd.measurable.comp (measurable_snd.prodMk hm)
  have hFm : AEStronglyMeasurable (Function.uncurry F) (ν.prod τ) :=
    hWm.mul ((hDA.inner hm).stronglyMeasurable.aestronglyMeasurable)
  have hE : AEStronglyMeasurable E ν := by
    have h := (hFm.indicator hU).integral_prod_right'
    convert h using 1
    funext t
    have hJ := Transport.band_measurable S B.hs.le c C t
    unfold E
    rw [← integral_indicator hJ]
    rfl
  have hN : ∀ᵐ t ∂ν, 0 ≤ E t := ae_of_all _ fun t => integral_nonneg_of_ae (ae_restrict_of_ae
    (pair.2.2.1.2.1.mono fun x hx => mul_nonneg ((S.weight_bounded B.hs.le).1 x)
      ((pair.2.2.2 x hx).2.1.2.2.1 _)))
  refine ⟨hE,(hasFiniteIntegral_iff_ofReal hN).mpr ?_⟩
  refine (le_of_eq (lintegral_congr_ae ?_)).trans_lt hFin
  filter_upwards [Comparison.ae_time T] with t ht
  let J := centralBand c C s S.scale t
  let Cw := ∑ i ∈ S.indices,S.c i*(S.component i).M^4
  have hCw : 0 ≤ Cw := Finset.sum_nonneg fun i hi =>
    mul_nonneg (S.positive i hi).le (pow_nonneg (S.component i).M_nonneg _)
  have hW₀ := (S.weight_bounded B.hs.le).1
  have hWb : ∀ᵐ x ∂τ, 0 ≤ S.weight x ∧ S.weight x ≤ Cw :=
    (S.weight_bounded B.hs.le).2.2.mono fun x hx => ⟨hW₀ x,hx⟩
  have hFI : Integrable (F t) (τ.restrict J) := (actual_central_cutoff_wedge_cost hn p pair (hH t ht) hCw hW hWb
    (show Continuous (fun _ : Amb n => (0 : RankThree n)) from continuous_const) J).1
  have hFN : 0 ≤ᵐ[τ.restrict J] F t := ae_restrict_of_ae
    (pair.2.2.1.2.1.mono fun x hx => mul_nonneg (hW₀ x) ((pair.2.2.2 x hx).2.1.2.2.1 _))
  exact ofReal_integral_eq_lintegral_ofReal hFI hFN

end YauGap.Geometry
