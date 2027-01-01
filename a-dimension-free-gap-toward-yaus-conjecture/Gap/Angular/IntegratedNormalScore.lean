module

public import Gap.Core.Hamilton
public import Gap.Core.Heat
public import Gap.Angular.MeasurableNormalLaw
public import Gap.Geometry.HeatDensityComparison

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff Topology

@[expose] public section

namespace YauGap.Heat

open YauGap.Geometry

variable {n : ℕ} {x : Amb n} {t : ℝ}

noncomputable def heatMass (n : ℕ) (τ : Measure (Amb n)) (x : Amb n) (t : ℝ) : ℝ :=
  ∫ y, kernel n t x y ∂τ

noncomputable def normalScoreEnergy (n : ℕ) (A : Amb n → End n) (x : Amb n) (t : ℝ) (y : Amb n) : ℝ :=
  ⟪complement A y (gradS (kernel n t x) y), gradS (kernel n t x) y⟫ / kernel n t x y

theorem heatMass_hasDerivAt (hn : 0 < n) {τ : Measure (Amb n)} {A : Amb n → End n}
    (h : IsStress τ A) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n) :
    HasDerivAt (heatMass n τ x) (∫ y, lapS (kernel n t x) y ∂τ) t := by
  have hd : HasDerivAt (heatMass n τ x) (flow 1 τ (fun _ ↦ 1) t x) t := by
    have hflow := flow_deriv hn h ht (continuous_const (y := (1:ℝ))) hx
    apply hflow.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun r ↦ by simp [heatMass,flow,kernel,profile]
  refine hd.congr_deriv ?_
  unfold flow
  apply integral_congr_ae
  filter_upwards [h.2.1] with y hy
  change series n 1 0 t (coord x y) * 1 = lapS (profile n t ∘ coord x) y
  rw [profile_equation hn hx hy ht, mul_one]

theorem normalScoreEnergy_integrable (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n) :
    Integrable (normalScoreEnergy n A x t) (weighted ρ) := by
  let K := kernel n t x
  have hK := kernel_slice hn ht x
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  have ha : ∀ᵐ y ∂weighted ρ, y ∈ S :=
    h.2.2.1.2.1.mono (fun y hy ↦ by simpa [S, Metric.mem_sphere, dist_zero_right, dist_zero_left] using hy)
  have hc : ContinuousOn (normalScoreEnergy n A x t) S := by
    have hG := (contDiff_gradS hK).continuous
    apply (((continuous_complement h.2.1.continuous).clm_apply hG).inner hG).continuousOn.div
      hK.continuous.continuousOn
    intro y hy
    have hy' : ‖y‖ = Real.sqrt n := by simpa [S, Metric.mem_sphere, dist_zero_right, dist_zero_left] using hy
    exact (kernel_positive hn ht hx hy').ne'
  have := h.2.2.1.1
  have hInt := hc.integrableOn_compact (μ := weighted ρ) (isCompact_sphere (0 : Amb n) _)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ha] at hInt

/-- The true integrated normal log-score bound, with the time derivative
of the heat density and the coefficient (1/(2t)). -/
theorem normalScoreEnergy_integral_le (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n) :
    (∫ y, normalScoreEnergy n A x t y ∂weighted ρ) ≤
      deriv (heatMass n (weighted ρ) x) t + heatMass n (weighted ρ) x t / (2*t) := by
  let K := kernel n t x
  have hs : IsStress (weighted ρ) A := h.2.2.1
  have hK := kernel_slice hn ht x
  have hL := hs.integrable (contDiff_lapS hK).continuous
  have hA := integrable_Lop hs hK
  have hI := hs.integrable hK.continuous
  refine (integral_mono_ae (normalScoreEnergy_integrable hn h ht hx)
    ((hL.add hA).add (hI.div_const (2*t))) ?_).trans_eq ?_
  · filter_upwards [hs.2.1,hs.2.2.2.1] with y hy hyA
    exact complement_score_le hn ht hx hy hyA
  · have he := (heatMass_hasDerivAt hn hs ht hx).deriv
    change (∫ y, lapS K y + Lop A K y + K y / (2*t) ∂weighted ρ) = _
    have hLA : Integrable (fun y ↦ lapS K y + Lop A K y) (weighted ρ) := hL.add hA
    have hID : Integrable (fun y ↦ K y / (2*t)) (weighted ρ) := hI.div_const (2*t)
    rw [integral_add hLA hID, integral_add hL hA,
      integral_Lop_zero hn hs hK, add_zero, integral_div, he, heatMass]

end YauGap.Heat
