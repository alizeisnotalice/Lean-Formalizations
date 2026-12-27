module
public import R551.ActualComplexMagnitudeLimit
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Analytic.Uniqueness
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

def complexExponent {d : ℕ} (ξ a t : Space d) : ℂ :=
  (⟪a,t⟫:ℝ) - (⟪ξ,t⟫:ℝ)*Complex.I

def lineFrequency {d : ℕ} (ξ a u v : Space d) (z : ℂ) : Space d :=
  ξ + z.re • u - z.im • v

def lineWeight {d : ℕ} (ξ a u v : Space d) (z : ℂ) : Space d :=
  a + z.re • v + z.im • u

def lineLaplace {d : ℕ} (f : Space d → ℂ) (ξ a u v : Space d) (z : ℂ) : ℂ :=
  ∫ t, f t*Complex.exp (complexExponent ξ a t + z*complexExponent u v t)

theorem complexExponent_norm {d : ℕ} (ξ a t : Space d) :
    ‖complexExponent ξ a t‖ ≤ (‖a‖+‖ξ‖)*‖t‖ := by
  unfold complexExponent
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
  have h₁ := norm_inner_le_norm (𝕜:=ℝ) a t
  have h₂ := norm_inner_le_norm (𝕜:=ℝ) ξ t
  linarith

theorem complexExponent_continuous {d : ℕ} (ξ a : Space d) :
    Continuous (complexExponent ξ a) := by unfold complexExponent; fun_prop

theorem lineWeight_continuous {d : ℕ} (ξ a u v : Space d) :
    Continuous (lineWeight ξ a u v) := by unfold lineWeight; fun_prop

theorem lineExponent_eq {d : ℕ} (ξ a u v t : Space d) (z : ℂ) :
    complexExponent ξ a t+z*complexExponent u v t =
      complexExponent (lineFrequency ξ a u v z) (lineWeight ξ a u v z) t := by
  apply Complex.ext
  · simp [complexExponent,lineFrequency,lineWeight,Complex.mul_re,Complex.mul_im,
      inner_add_left,inner_sub_left,real_inner_smul_left]
    ring
  · simp [complexExponent,lineFrequency,lineWeight,Complex.mul_re,Complex.mul_im,
      inner_add_left,inner_sub_left,real_inner_smul_left]
    ring

theorem complexExponent_exp_norm {d : ℕ} (ξ a t : Space d) :
    ‖Complex.exp (complexExponent ξ a t)‖=Real.exp (⟪a,t⟫) := by
  simp [complexExponent,Complex.norm_exp,Complex.mul_re]

theorem lineLaplace_eq {d : ℕ} (f : Space d → ℂ) (ξ a u v : Space d) (z : ℂ) :
    lineLaplace f ξ a u v z =
      fourierLaplace f (lineFrequency ξ a u v z) (lineWeight ξ a u v z) := by
  unfold lineLaplace fourierLaplace angularFourier tiltedSignal
  apply integral_congr_ae
  filter_upwards with t
  rw [lineExponent_eq,complexExponent,sub_eq_add_neg,Complex.exp_add,
    angularModulation,Complex.ofReal_exp]
  ring_nf

theorem polynomial_exp_margin {σ τ r : ℝ} (hστ : τ<σ) (hr : 0≤r) :
    r * Real.exp (τ*r) ≤ (σ-τ)⁻¹ * Real.exp (σ*r) := by
  have hp : 0<σ-τ := sub_pos.mpr hστ
  have h : (σ-τ)*r ≤ Real.exp ((σ-τ)*r) := by
    simpa using Real.pow_div_factorial_le_exp ((σ-τ)*r) (mul_nonneg hp.le hr) 1
  have h' : r ≤ (σ-τ)⁻¹ * Real.exp ((σ-τ)*r) := by
    rw [←div_eq_inv_mul]
    exact (le_div_iff₀ hp).mpr (by linarith)
  calc _ ≤ ((σ-τ)⁻¹*Real.exp ((σ-τ)*r))*Real.exp (τ*r) := by gcongr
    _ = _ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring

theorem lineLaplace_differentiableAt {d : ℕ} {f : Space d → ℂ} (ξ a u v : Space d)
    {σ : ℝ} (hf : AEStronglyMeasurable f volume) (hm : exponentialMoment σ f)
    {z : ℂ} (hz : ‖lineWeight ξ a u v z‖<σ) :
    DifferentiableAt ℂ (lineLaplace f ξ a u v) z := by
  let τ := (‖lineWeight ξ a u v z‖+σ)/2
  have hτ : ‖lineWeight ξ a u v z‖<τ := by dsimp [τ]; linarith
  have hτσ : τ<σ := by dsimp [τ]; linarith
  let s : Set ℂ := {z' | ‖lineWeight ξ a u v z'‖<τ}
  have hs : s∈𝓝 z := (lineWeight_continuous ξ a u v).norm.continuousAt
    (eventually_lt_nhds hτ)
  let F (z' : ℂ) (t : Space d) := f t*Complex.exp
    (complexExponent ξ a t+z'*complexExponent u v t)
  let F' (z' : ℂ) (t : Space d) := f t* (Complex.exp
    (complexExponent ξ a t+z'*complexExponent u v t)*complexExponent u v t)
  have hmF (w : ℂ) : AEStronglyMeasurable (F w) volume := by
    have h1 := complexExponent_continuous ξ a
    have h2 := complexExponent_continuous u v
    exact hf.mul (show Continuous (fun t => Complex.exp (complexExponent ξ a t+w*complexExponent u v t)) by fun_prop).aestronglyMeasurable
  have hmF' : AEStronglyMeasurable (F' z) volume := by
    have h1 := complexExponent_continuous ξ a
    have h2 := complexExponent_continuous u v
    exact hf.mul (show Continuous (fun t => Complex.exp (complexExponent ξ a t+z*complexExponent u v t)*complexExponent u v t) by fun_prop).aestronglyMeasurable
  have hF : Integrable (F z) := by
    apply Integrable.mono' hm (hmF _)
    filter_upwards with t
    change ‖f t*Complex.exp (complexExponent ξ a t+z*complexExponent u v t)‖≤_
    rw [norm_mul,lineExponent_eq,complexExponent_exp_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))
  let C := (‖v‖+‖u‖)*(σ-τ)⁻¹
  have hb : ∀ᵐ t ∂volume, ∀ w∈s, ‖F' w t‖≤C*(‖f t‖*Real.exp (σ*‖t‖)) := by
    filter_upwards with t
    intro w hw
    change ‖lineWeight ξ a u v w‖<τ at hw
    change ‖f t*(Complex.exp (complexExponent ξ a t+w*complexExponent u v t)*complexExponent u v t)‖≤_
    rw [norm_mul,norm_mul,lineExponent_eq,complexExponent_exp_norm]
    calc
      _ ≤ ‖f t‖*(Real.exp (τ*‖t‖)*((‖v‖+‖u‖)*‖t‖)) := by
        gcongr
        · exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw.le (norm_nonneg _))
        · exact complexExponent_norm _ _ _
      _ = (‖v‖+‖u‖)*‖f t‖*(‖t‖*Real.exp (τ*‖t‖)) := by ring
      _ ≤ (‖v‖+‖u‖)*‖f t‖*((σ-τ)⁻¹*Real.exp (σ*‖t‖)) := by
        exact mul_le_mul_of_nonneg_left (polynomial_exp_margin hτσ (norm_nonneg t)) (by positivity)
      _ = _ := by dsimp [C]; ring
  have hd : ∀ᵐ t ∂volume, ∀ w∈s, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards with t
    intro w hw
    have h := (hasDerivAt_const w (complexExponent ξ a t)).add
      ((hasDerivAt_id w).mul_const (complexExponent u v t))
    simpa [F,F',Function.comp_def] using h.cexp.const_mul (f t)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall hmF) hF hmF' hb (hm.const_mul C) hd).2
  exact h.differentiableAt

end R551
