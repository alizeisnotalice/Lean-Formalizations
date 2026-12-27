module
public import R551.ActualFourierUniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set Metric MeasureTheory
open scoped RealInnerProductSpace

theorem analytic_phase_match_at {F G : ℂ→ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hc : IsPreconnected U) {z₀ : ℂ} (hz₀ : z₀∈U)
    (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U)
    (hne : G z₀≠0) (hmod : ∀ᶠ z in 𝓝 z₀, ‖F z‖=‖G z‖) :
    ‖F z₀/G z₀‖=1 ∧ ∀ z∈U, F z=(F z₀/G z₀)*G z := by
  have hUev : ∀ᶠ z in 𝓝 z₀, z∈U := hU.mem_nhds hz₀
  have hGev : ∀ᶠ z in 𝓝 z₀, G z≠0 := ((hG z₀ hz₀).continuousWithinAt.continuousAt (hU.mem_nhds hz₀)).eventually_ne hne
  have hloc : ∀ᶠ z in 𝓝 z₀, z∈U ∧ G z≠0 ∧ ‖F z‖=‖G z‖ :=
    hUev.and (hGev.and hmod)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hloc
  have hc₀ (z : ℂ) (hz : z∈ball z₀ r) : ‖F z/G z‖=1 := by
    have hb := hball hz
    rw [norm_div,hb.2.2,div_self (norm_ne_zero_iff.mpr hb.2.1)]
  have hdiff : DifferentiableOn ℂ (fun z => F z/G z) (ball z₀ r) := by
    apply (hF.mono (fun z hz => (hball hz).1)).div (hG.mono (fun z hz => (hball hz).1))
    exact fun z hz => (hball hz).2.1
  have hm : IsMaxOn (norm ∘ fun z => F z/G z) (ball z₀ r) z₀ := by
    intro z hz
    change ‖F z/G z‖ ≤ ‖F z₀/G z₀‖
    rw [hc₀ z hz,hc₀ z₀ (mem_ball_self hr)]
  have he := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball z₀ r).isPreconnected isOpen_ball hdiff (mem_ball_self hr) hm
  have he' : F =ᶠ[𝓝 z₀] fun z => (F z₀/G z₀)*G z := by
    filter_upwards [ball_mem_nhds z₀ hr] with z hz
    have h := he hz
    change F z/G z=F z₀/G z₀ at h
    exact (div_eq_iff (hball hz).2.1).mp h
  exact ⟨hc₀ z₀ (mem_ball_self hr),
    (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (((differentiableOn_const (F z₀/G z₀)).mul hG).analyticOnNhd hU) hc hz₀ he'⟩

def laplaceLineDomain {d : ℕ} (a u v : Space d) (σ : ℝ) : Set ℂ :=
  {z | ‖a+z.re • v+z.im • u‖<σ}

theorem laplaceLineDomain_open {d : ℕ} (a u v : Space d) (σ : ℝ) :
    IsOpen (laplaceLineDomain a u v σ) := by
  exact isOpen_lt (lineWeight_continuous 0 a u v).norm continuous_const

theorem laplaceLineDomain_convex {d : ℕ} (a u v : Space d) (σ : ℝ) :
    Convex ℝ (laplaceLineDomain a u v σ) := by
  intro z hz w hw c e hc he hsum
  change ‖a+z.re • v+z.im • u‖<σ at hz
  change ‖a+w.re • v+w.im • u‖<σ at hw
  change ‖a+(c • z+e • w).re • v+(c • z+e • w).im • u‖<σ
  have hid : a+(c • z+e • w).re • v+(c • z+e • w).im • u =
    c • (a+z.re • v+z.im • u)+e • (a+w.re • v+w.im • u) := by
    simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
    conv_lhs => rw [←show c • a+e • a = a by rw [←add_smul,hsum,one_smul]]
    module
  rw [hid]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc,abs_of_nonneg he]
  have h : 0 < c*(σ-‖a+z.re • v+z.im • u‖)+e*(σ-‖a+w.re • v+w.im • u‖) := by
    rcases lt_or_eq_of_le hc with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr hz)) (mul_nonneg he (sub_nonneg.mpr hw.le))
    · have he' : 0<e := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hc (sub_nonneg.mpr hz.le)) (mul_pos he' (sub_pos.mpr hw))
  nlinarith [congrArg (fun r : ℝ => r*σ) hsum]

theorem lineLaplace_differentiableOn {d : ℕ} {f : Space d → ℂ} (ξ a u v : Space d)
    {σ : ℝ} (hf : AEStronglyMeasurable f MeasureTheory.volume) (hm : exponentialMoment σ f) :
    DifferentiableOn ℂ (lineLaplace f ξ a u v) (laplaceLineDomain a u v σ) :=
  fun _ hz => (lineLaplace_differentiableAt ξ a u v hf hm hz).differentiableWithinAt

theorem lineLaplace_at_zero {d : ℕ} {f : Space d → ℂ} (ξ a u v : Space d) :
    lineLaplace f ξ a u v 0 = fourierLaplace f ξ a := by
  rw [lineLaplace_eq]
  simp [lineFrequency,lineWeight]

theorem lineLaplace_at_one {d : ℕ} {f : Space d → ℂ} (ξ a u v : Space d) :
    lineLaplace f ξ a u v 1 = fourierLaplace f (ξ+u) (a+v) := by
  rw [lineLaplace_eq]
  simp [lineFrequency,lineWeight]

end R551
