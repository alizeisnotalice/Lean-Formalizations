module

public import Gap.Moving.HeatNormalScore

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem integrable_densityTimes (h : SmoothPair ρ A) {F : Amb n → ℝ}
    (hF : Integrable F (weighted ρ)) :
    Integrable (fun y => ρ y * F y) (round n) := by
  have hm : Measurable (fun y => ENNReal.ofReal (ρ y)) :=
    ENNReal.measurable_ofReal.comp h.1.continuous.measurable
  apply ((integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hF).congr
  filter_upwards [round_support n] with y hy
  rw [ENNReal.toReal_ofReal (h.2.2.2 y hy).1.le, smul_eq_mul]

theorem kernel_roundLap_symm (hn : 0 < n) {x y : Amb n} {t : ℝ} (ht : 0 < t)
    (hx : ‖x‖ = Real.sqrt n) (hy : ‖y‖ = Real.sqrt n) :
    lapS (fun z => kernel n t z y) x = lapS (kernel n t x) y := by
  have he₁ : (fun z => kernel n t z y) = kernel n t y :=
    funext fun z => kernel_symm _ _ _
  have he₂ : (fun r => kernel n r y x) = fun r => kernel n r x y :=
    funext fun _ => kernel_symm _ _ _
  rw [he₁, ← (kernel_heat hn hy hx ht).deriv, he₂, (kernel_heat hn hx hy ht).deriv]

theorem stressHeatApply_lap (hn : 0 < n) (h : SmoothPair ρ A) {x : Amb n} {t : ℝ}
    (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n) {F : Amb n → ℝ} (hF : Integrable F (weighted ρ)) :
    lapS (fun y => stressHeatApply (weighted ρ) F t y) x =
      ∫ y, lapS (kernel n t x) y * F y ∂weighted ρ := by
  have he : (fun y => stressHeatApply (weighted ρ) F t y) =
      (fun z => ∫ y, (ρ y * F y) • kernel n t z y ∂round n) := by
    funext z
    rw [stressHeatApply, weighted_integral_eq_mul h]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by dsimp only; rw [smul_eq_mul]; ring
  rw [he, roundLap_weighted_integral (kernel_smooth hn ht) (integrable_densityTimes h hF),
    weighted_integral_eq_mul h]
  apply integral_congr_ae
  filter_upwards [round_support n] with y hy
  rw [kernel_roundLap_symm hn ht hx hy, smul_eq_mul]
  ring

theorem stressHeatApply_smooth (hn : 0 < n) (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {F : Amb n → ℝ} (hF : Integrable F (weighted ρ)) :
    ContDiff ℝ ∞ (fun y => stressHeatApply (weighted ρ) F t y) := by
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  have hτS : ∀ᵐ y ∂weighted ρ, y ∈ S := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using h.2.2.1.2.1
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hk := kernel_smooth hn ht
  have hg := hF.aestronglyMeasurable
  let g := hg.mk F
  have hi : Integrable g (weighted ρ) := hF.congr hg.ae_eq_mk
  have hs := contDiffOn_weighted_integral_compact_support (weighted ρ) (isCompact_sphere _ _)
    hτS isOpen_univ (F := kernel n t) hk.contDiffOn hi hg.stronglyMeasurable_mk.measurable
  rw [← contDiffOn_univ]
  exact hs.congr fun y _ => integral_congr_ae (hg.ae_eq_mk.mono fun z hz => by
    change kernel n t y z * F z = kernel n t y z * g z
    rw [hz])

theorem stressHeatApply_hasFDerivAt (hn : 0 < n) (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {F : Amb n → ℝ} (hF : Integrable F (weighted ρ)) (x : Amb n) :
    HasFDerivAt (fun z => stressHeatApply (weighted ρ) F t z)
      (∫ y, F y • fderiv ℝ (fun z => kernel n t z y) x ∂weighted ρ) x := by
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  have hτS : ∀ᵐ y ∂weighted ρ, y ∈ S := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using h.2.2.1.2.1
  have hc : ContDiffOn ℝ 1 (Function.uncurry (kernel n t)) (univ ×ˢ S) :=
    ((kernel_smooth hn ht).of_le (by simp)).contDiffOn
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hd := hasFDerivAt_weighted_integral_compact_support (weighted ρ)
    (isCompact_sphere _ _) hτS isOpen_univ hc hF (mem_univ x)
  convert hd using 1
  funext z
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

end YauGap.Moving
