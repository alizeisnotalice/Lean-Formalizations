module
public import Gap.Core.Transfer.Marker

/-! # Pointwise absorption and integrated inequalities for two quadratic costs -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem skew_le {a b c f l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 2 * |c| ≤ a + b) (hf : |f| ≤ M) (hl : |l| ≤ M) :
    |f*c - l*b| ≤ (2*M) * (a+b) := by
  have hM := (abs_nonneg _).trans hf
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hb]
  have h1 := mul_le_mul_of_nonneg_right hf (abs_nonneg c)
  have h2 := mul_le_mul_of_nonneg_right hl hb
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hc hM,mul_nonneg hM ha,mul_nonneg hM hb]

theorem abs_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) :
    2*|⟪a,b⟫_ℝ| ≤ ‖a‖^2 + ‖b‖^2 := by
  nlinarith only [abs_real_inner_le_norm a b,sq_nonneg (‖a‖-‖b‖)]

theorem quadratic_pair {x : Amb n} {T : End n} (ht : Admissible x T) (a b : Amb n) :
    2*|⟪T a,b⟫_ℝ| ≤ ⟪T a,a⟫_ℝ + ⟪T b,b⟫_ℝ := by
  have h1 := ht.2.2.1 (a-b)
  have h2 := ht.2.2.1 (a+b)
  have h3 := (ht.2.1 b a).trans (real_inner_comm (T a) b)
  simp only [map_sub,map_add,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,h3]
    at h1 h2
  rcases le_total 0 ⟪T a,b⟫_ℝ with hp|hp
  · rw [abs_of_nonneg hp]; linarith only [h1]
  · rw [abs_of_nonpos hp]; linarith only [h2]

theorem two_costs {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f a b : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hp : ∀ᵐ x ∂μ, |f x| ≤ M*(a x+b x)) :
    |∫ x, f x ∂μ| ≤ M*((∫ x, a x ∂μ)+(∫ x, b x ∂μ)) := by
  have hi : Integrable (fun x => a x + b x) μ := ha.add hb
  rw [← integral_add ha hb,← integral_const_mul]
  by_cases h : Integrable f μ
  · exact (abs_integral_le_integral_abs).trans (integral_mono_ae h.abs (hi.const_mul _) hp)
  · rw [integral_undef h,abs_zero]
    exact integral_nonneg_of_ae (hp.mono fun x hx => (abs_nonneg _).trans hx)

theorem cont_tensE (hU : Continuous U) : Continuous (fun x => hsSq (U x)) :=
  ((Geometry.tensorCoordinates.continuous_of_finiteDimensional.comp hU).norm.pow 2)

theorem cont_corr (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Continuous (correctedTensor ρ A s f g) :=
  ((continuous_const (y := s)).smul (contDiff_covD (contDiff_gradS hf)).continuous).add
    ((h.1.continuous.mul hg.continuous).smul (contDiff_proj.continuous.sub h.2.1.continuous))

end YauGap.Transfer
