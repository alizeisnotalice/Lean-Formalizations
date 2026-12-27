module
public import R551.ActualAmplitudeLimit
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
@[expose] public section
noncomputable section
namespace R551
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal FourierTransform

/-- The exact angular-frequency modulation in the manuscript. -/
def angularModulation {d : ℕ} (ξ t : Space d) : ℂ :=
  Complex.exp ((-(⟪ξ,t⟫:ℝ):ℂ)*Complex.I)

def angularFourier {d : ℕ} (f : Space d → ℂ) (ξ : Space d) : ℂ :=
  ∫ t, f t * angularModulation ξ t

def actualSTFT {d : ℕ} (w f : Space d → ℂ) (z : Space d × Space d) : ℂ :=
  ∫ t, f t * w (t-z.1) * angularModulation z.2 t

def exponentialMoment {d : ℕ} (σ : ℝ) (f : Space d → ℂ) : Prop :=
  Integrable (fun t => ‖f t‖ * Real.exp (σ*‖t‖))

def exponentialSignal {d : ℕ} (f : Space d → ℂ) : Prop :=
  MemLp f 2 volume ∧ ∃ σ : ℝ, 0<σ ∧ exponentialMoment σ f

def tiltedSignal {d : ℕ} (f : Space d → ℂ) (a : Space d) : Space d → ℂ :=
  fun t => f t * (Real.exp (⟪a,t⟫):ℂ)

def fourierLaplace {d : ℕ} (f : Space d → ℂ) (ξ a : Space d) : ℂ :=
  angularFourier (tiltedSignal f a) ξ

def actualPhaseEquivalent {d : ℕ} (f g : Space d → ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖=1 ∧ f =ᵐ[volume] fun t => c*g t

def actualRetrieval {d : ℕ} (w : Space d → ℂ) (signalClass : (Space d → ℂ) → Prop) : Prop :=
  ∀ (A : (Fin (2*d) → ℝ) ≃L[ℝ] (Space d × Space d)) b
    (S : Set (Space d × Space d)), S.Finite →
    ∀ f g, signalClass f → signalClass g →
      (∀ z, FullRankAffinePoint A b z → z∉S →
        ‖actualSTFT w f z‖=‖actualSTFT w g z‖) → actualPhaseEquivalent f g

theorem angularModulation_norm {d : ℕ} (ξ t : Space d) : ‖angularModulation ξ t‖=1 := by
  unfold angularModulation
  rw [Complex.norm_exp]
  simp

theorem angularModulation_continuous {d : ℕ} (ξ : Space d) :
    Continuous (angularModulation ξ) := by
  unfold angularModulation
  fun_prop

theorem angularFourier_eq_standard {d : ℕ} (f : Space d → ℂ) (ξ : Space d) :
    angularFourier f ξ = 𝓕 f ((2*Real.pi)⁻¹ • ξ) := by
  rw [angularFourier,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with t
  rw [angularModulation,real_inner_smul_right,real_inner_comm t ξ,smul_eq_mul,mul_comm]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem angularFourier_continuous {d : ℕ} {f : Space d → ℂ} (hf : Integrable f) :
    Continuous (angularFourier f) := by
  have hlp := memLp_one_iff_integrable.mpr hf
  have hc : Continuous (𝓕 f) := by
    rw [←Real.fourierTransform_toLp hlp]
    exact (Real.Lp.fourierTransform (hlp.toLp f)).continuous
  have h : angularFourier f = fun ξ => 𝓕 f ((2*Real.pi)⁻¹ • ξ) := funext (angularFourier_eq_standard f)
  rw [h]
  have hs : Continuous (fun ξ : Space d => (2*Real.pi)⁻¹ • ξ) := by fun_prop
  exact hc.comp hs

theorem angularFourier_vanishes {d : ℕ} (f : Space d → ℂ) (ξ : ℕ → Space d)
    (hξ : Tendsto (fun j => ‖ξ j‖) atTop atTop) :
    Tendsto (fun j => angularFourier f (ξ j)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun j => ‖(2*Real.pi)⁻¹ • ξ j‖) atTop atTop := by
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(2*Real.pi)⁻¹)]
    exact hξ.const_mul_atTop (by positivity)
  have hc := tendsto_norm_atTop_iff_cobounded.mp hnorm
  have ht := (tendsto_integral_exp_inner_smul_cocompact f).comp
    (show Tendsto (fun j => (2*Real.pi)⁻¹•ξ j) atTop (cocompact (Space d)) by
      rwa [← Metric.cobounded_eq_cocompact])
  exact ht.congr (fun j => (angularFourier_eq_standard f (ξ j)).symm)

theorem tiltedSignal_integrable {d : ℕ} {f : Space d → ℂ} {σ : ℝ}
    (hf : AEStronglyMeasurable f volume) (hm : exponentialMoment σ f)
    {a : Space d} (ha : ‖a‖≤σ) : Integrable (tiltedSignal f a) := by
  unfold tiltedSignal
  apply Integrable.mono' hm (hf.mul (by fun_prop))
  filter_upwards with t
  change ‖f t * (↑(Real.exp (⟪a,t⟫)) : ℂ)‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg t)))) (norm_nonneg _)

end R551
