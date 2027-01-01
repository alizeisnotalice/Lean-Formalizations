module

public import Gap.Moving.HeatBandBootstrap

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

open YauGap.Heat

private theorem logBandDistance_lipschitz_one (Clo Chi x y : ℝ) :
    logBandDistance Clo Chi x ≤ logBandDistance Clo Chi y+|x-y| := by
  have hz : 0 ≤ logBandDistance Clo Chi y := le_max_left _ _
  have hLo : Clo-y ≤ logBandDistance Clo Chi y := (le_max_left _ _).trans (le_max_right _ _)
  have hHi : y-Chi ≤ logBandDistance Clo Chi y := (le_max_right _ _).trans (le_max_right _ _)
  apply max_le (add_nonneg hz (abs_nonneg _))
  exact max_le (by linarith only [hLo,neg_le_abs (x-y)]) (by linarith only [hHi,le_abs_self (x-y)])

/-- Propagate a short-time Gaussian band profile by one longer heat step,
using the two endpoint movements of the common logarithmic levels. -/
theorem round_heat_spread_band (hn : 0 < n) {f g G : Amb n → ℝ}
    (hg : Measurable g) (hG : Measurable G) {D K c r τ h Δ Clo Chi : ℝ}
    (hD : 0 < D) (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r)
    (hrc : r ≤ c/4) (hrD : r ≤ 1/(64*D)) (hτ : 0 < τ) (hh : 0 < h) (hhτ : h ≤ τ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hfI : Integrable f (roundTransition n h x))
    (hf : ∀ y, ‖y‖ = Real.sqrt n → f y ≤ K*Real.exp (-(c*(logBandDistance Clo Chi (g y))^2)))
    (hDrift : ∀ y, ‖y‖ = Real.sqrt n → |(g y-g x)-(G y-G x)| ≤ Δ)
    (hGauss : ∀ B, 2*(D/τ)*h ≤ B →
      (∫ y in {y | B < |G y-G x|}, kernel n h x y ∂round n) ≤ 2*Real.exp (-(B^2*τ/(16*D*h)))) :
    let d := max 0 (logBandDistance Clo Chi (g x)-Δ)
    (∫ y, f y ∂roundTransition n h x) ≤
      (3*Real.exp (r*(4*D)^2))*K*Real.exp (-(r*d^2)) := by
  let d := max 0 (logBandDistance Clo Chi (g x)-Δ)
  let μ := roundTransition n h x
  let : IsProbabilityMeasure μ := roundTransition_probability hn hh hx
  have hd₀ : 0 ≤ d := le_max_left _ _
  have hr₀ := hr.le
  have hmu : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n := roundTransition_support n h x
  have hAll : ∀ y, ‖y‖ = Real.sqrt n → f y ≤ K := fun y hy =>
    (hf y hy).trans (mul_le_of_le_one_right hK (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le (sq_nonneg _)))))
  change (∫ y, f y ∂μ) ≤ _
  by_cases hdS : d ≤ 4*D
  · have hmass := integral_mono_ae hfI (integrable_const K) (hmu.mono fun y hy => hAll y hy)
    change (∫ y, f y ∂μ) ≤ ∫ _ : Amb n, K ∂μ at hmass
    rw [integral_const,Measure.real,MeasureTheory.measure_univ,ENNReal.toReal_one,one_smul] at hmass
    have he : 1 ≤ Real.exp (r*(4*D)^2)*Real.exp (-(r*d^2)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by
        have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀ hdS 2) hr₀
        linarith only [h])
    refine hmass.trans ?_
    calc
      _ ≤ K*(3*(Real.exp (r*(4*D)^2)*Real.exp (-(r*d^2)))) := le_mul_of_one_le_right hK (by linarith only [he])
      _ = _ := by ring
  · let B := {y | d/2 < |G y-G x|}
    have hB : MeasurableSet B := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hG.sub (measurable_const (a := G x))))
    have hbd : 2*(D/τ)*h ≤ d/2 := by
      have he : 2*(D/τ)*h ≤ 2*D := by
        calc
          _ = (2*D)*(h/τ) := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hτ).mpr hhτ)
      linarith only [he,lt_of_not_ge hdS]
    have hb := hGauss (d/2) hbd
    change (∫ y in B, kernel n h x y ∂round n) ≤ _ at hb
    rw [← roundTransition_real_apply hn hh hx hB] at hb
    have he : r*d^2 ≤ (d/2)^2*τ/(16*D*h) := by
      have h₁ := mul_le_mul_of_nonneg_right hrD (sq_nonneg d)
      refine h₁.trans ?_
      have heq : (d/2)^2*τ/(16*D*h) = ((1/(64*D))*d^2)*(τ/h) := by ring
      rw [heq]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div hh).mpr hhτ)
    have hb' : (μ B).toReal ≤ 2*Real.exp (-(r*d^2)) := hb.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg he)) (by norm_num))
    have hBad := integral_mono_ae hfI.restrict (integrable_const K)
      ((ae_restrict_of_ae (s := B) hmu).mono fun y hy => hAll y hy)
    rw [setIntegral_const,smul_eq_mul] at hBad
    have hBad' : (∫ y in B, f y ∂μ) ≤ (2*K)*Real.exp (-(r*d^2)) := by
      have hh := mul_le_mul_of_nonneg_right hb' hK
      exact hBad.trans (hh.trans_eq (by ring))
    have hGood : ∀ᵐ y ∂μ.restrict Bᶜ, f y ≤ K*Real.exp (-(r*d^2)) := by
      filter_upwards [ae_restrict_of_ae (s := Bᶜ) hmu,ae_restrict_mem hB.compl] with y hy hyB
      have h₀ : |G y-G x| ≤ d/2 := le_of_not_gt (show ¬ d/2 < |G y-G x| from hyB)
      have h₁ := abs_add_le ((g y-g x)-(G y-G x)) (G y-G x)
      rw [sub_add_cancel] at h₁
      have hDg := logBandDistance_lipschitz_one Clo Chi (g x) (g y)
      rw [abs_sub_comm (g x) (g y)] at hDg
      have hΔ := hDrift y hy
      have hdP : 0 < d := hD.trans_le (by linarith only [lt_of_not_ge hdS,hD])
      have hdE : d = logBandDistance Clo Chi (g x)-Δ := max_eq_right (by
        by_contra! h; exact hdP.ne' (max_eq_left h.le))
      have he : d/2 ≤ logBandDistance Clo Chi (g y) := by linarith only [h₀,h₁,hDg,hΔ,hdE]
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ d/2) he 2
      have hPc := mul_le_mul_of_nonneg_left hp hc.le
      have hRc := mul_le_mul_of_nonneg_right hrc (sq_nonneg d)
      have hExp : r*d^2 ≤ c*(logBandDistance Clo Chi (g y))^2 := by nlinarith only [hPc,hRc]
      exact (hf y hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hExp)) hK)
    have hGood' := integral_mono_ae hfI.restrict (integrable_const (K*Real.exp (-(r*d^2)))) hGood
    rw [setIntegral_const,smul_eq_mul] at hGood'
    have hmass : (μ Bᶜ).toReal ≤ 1 := by
      have he := ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ Bᶜ))
      simpa only [MeasureTheory.measure_univ,ENNReal.toReal_one] using he
    have hGood'' : (∫ y in Bᶜ, f y ∂μ) ≤ K*Real.exp (-(r*d^2)) :=
      hGood'.trans (mul_le_of_le_one_left (by positivity) hmass)
    rw [← integral_add_compl hB hfI]
    refine (add_le_add hBad' hGood'').trans ?_
    have hM : 1 ≤ Real.exp (r*(4*D)^2) := Real.one_le_exp (by positivity)
    calc
      _ = 3*K*Real.exp (-(r*d^2)) := by ring
      _ ≤ _ := by
        have he := le_mul_of_one_le_left (show 0 ≤ 3*K*Real.exp (-(r*d^2)) by positivity) hM
        exact he.trans_eq (by ring)

end YauGap.Moving
