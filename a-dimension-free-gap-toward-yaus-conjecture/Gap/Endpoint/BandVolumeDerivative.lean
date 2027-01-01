module

public import Gap.Endpoint.ExactCommonBandProfile

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal

/-- The literal moving-band cutoff satisfies the volume-gradient part
of (P:16) even at arbitrarily short positive times. Its actual
gradient cost is supported in the same band controlled by (M:6). -/
theorem exact_band_volume_gradient_budget {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφB : ∀ y, |φ y| ≤ 1)
    (hSupp : ∀ y ∉ Icc c C, φ y = 0) :
    ∃ G ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {T : ℝ}, Transport.Range Q c C T →
        (∫⁻ t, ∫⁻ x, ENNReal.ofReal (s*‖(deriv φ (Q.scale t x/s)/s) • gradS (Q.scale t) x‖^2)
          ∂round n ∂logTime T) ≤
          ENNReal.ofReal G*
            (∫⁻ t, ENNReal.ofReal (s/t)*(round n) (centralBand c C s Q.scale t) ∂logTime T) := by
  obtain ⟨G,hG,hJet⟩ := exact_common_band_profile hc hcc hφ hφB hSupp
  refine ⟨G,hG,?_⟩
  intro n ρ A hn p h s ι Q T B
  have hTime : ∀ᵐ t ∂logTime T, t ∈ Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hTime] with t ht
  let S := centralBand c C s Q.scale t
  let dζ y := (deriv φ (Q.scale t y/s)/s) • gradS (Q.scale t) y
  let Lζ y := (deriv φ (Q.scale t y/s)/s)*lapS (Q.scale t) y+
    (deriv (deriv φ) (Q.scale t y/s)/s^2)*‖gradS (Q.scale t) y‖^2
  obtain ⟨_,hJ⟩ := hJet Q B ht
  have hS : MeasurableSet S := band_measurable Q B.hs.le c C t
  have hPt : ∀ᵐ x ∂round n,
      ENNReal.ofReal (s*‖dζ x‖^2) ≤ S.indicator (fun _ => ENNReal.ofReal (G*(s/t))) x := by
    filter_upwards [round_support n] with x hx
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
      apply ENNReal.ofReal_le_ofReal
      have hGrad : ‖dζ x‖^2 ≤ G/t := by
        have hTot : |Lζ x|+‖dζ x‖^2 ≤ G/t := (hJ x hx).2
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans hTot
      exact (mul_le_mul_of_nonneg_left hGrad B.hs.le).trans_eq (by ring)
    · have hZero : dζ x = 0 := ((hJ x hx).1 hxS).2.1
      rw [hZero,indicator_of_notMem hxS]
      simp
  refine (lintegral_mono_ae hPt).trans_eq ?_
  rw [lintegral_indicator_const hS,ENNReal.ofReal_mul hG,mul_assoc]

end YauGap.Endpoint
