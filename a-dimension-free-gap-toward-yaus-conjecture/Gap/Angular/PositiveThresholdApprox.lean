module

public import Gap.Angular.ActualClippedEnergy
public import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

noncomputable def positiveThreshold {X : Type*} (ε : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  Real.sqrt (f x^2+ε^2) + ε

theorem positiveThreshold_bounds {X : Type*} {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (x : X) :
    |f x| + ε ≤ positiveThreshold ε f x ∧ positiveThreshold ε f x ≤ |f x| + 2*ε := by
  have h1 : |f x| ≤ Real.sqrt (f x^2+ε^2) := by
    rw [← Real.sqrt_sq_eq_abs (f x)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have h2 : Real.sqrt (f x^2+ε^2) ≤ |f x|+ε := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith only [sq_abs (f x),mul_nonneg (abs_nonneg (f x)) hε.le]
  unfold positiveThreshold
  exact ⟨by linarith,by linarith⟩

theorem positiveThreshold_smooth {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {ε : ℝ}
    (hε : 0 < ε) : ContDiff ℝ ∞ (positiveThreshold ε f) :=
  (((hf.pow 2).add contDiff_const).sqrt (fun _ ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne')).add contDiff_const

theorem positiveThreshold_gradS {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {ε : ℝ}
    (hε : 0 < ε) (x : Amb n) :
    gradS (positiveThreshold ε f) x = (f x / Real.sqrt (f x^2+ε^2)) • gradS f x := by
  let R := fun y : ℝ ↦ Real.sqrt (y^2+ε^2) + ε
  have hn : 0 < f x^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hR : HasDerivAt R (f x / Real.sqrt (f x^2+ε^2)) (f x) := by
    have h := ((Real.hasDerivAt_sqrt hn.ne').comp (f x)
      ((hasDerivAt_pow 2 (f x)).add_const (ε^2))).add_const ε
    change HasDerivAt R _ _ at h
    convert h using 1
    have hr := (Real.sqrt_pos_of_pos hn).ne'
    push_cast
    field_simp
  have hfd := (hR.comp_hasFDerivAt x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (positiveThreshold ε f) x = _ at hfd
  unfold gradS gradient
  rw [hfd,map_smul,map_smul]

theorem positiveThreshold_coefficient_sq_le (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (z / Real.sqrt (z^2+ε^2))^2 ≤ 1 := by
  have hn : 0 < z^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  rw [div_pow,Real.sq_sqrt hn.le,div_le_one₀ hn]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem positiveThreshold_formNorm {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (hp : SmoothPair ρ A) {s : ℝ} (hs : 0 ≤ s) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {ε : ℝ} (hε : 0 < ε) :
    smoothFormNorm n ρ A s (positiveThreshold ε f) ≤ smoothFormNorm n ρ A s f + 2*ε := by
  let τ := weighted ρ
  let u := positiveThreshold ε f
  have hU := positiveThreshold_smooth hf hε
  have hStress : IsStress τ A := hp.2.2.1
  have hprob := hStress.1
  have h1 : energy τ A u ≤ energy τ A f := by
    have he (v : Amb n → ℝ) : (∫ x, ⟪A x (gradS v x),gradS v x⟫ ∂τ) = energy τ A v :=
      integral_congr_ae (hStress.2.2.2.1.mono (fun _ hx ↦ gradS_pair_eq_ambient hx))
    rw [← he u,← he f]
    have hi (v : Amb n → ℝ) (hv : ContDiff ℝ ∞ v) :
        Integrable (fun x ↦ ⟪A x (gradS v x),gradS v x⟫) τ :=
      hStress.integrable ((hp.2.1.continuous.clm_apply (contDiff_gradS hv).continuous).inner
        (𝕜 := ℝ) (contDiff_gradS hv).continuous)
    apply integral_mono_ae (hi u hU) (hi f hf)
    filter_upwards [hStress.2.2.2.1] with x hx
    change ⟪A x (gradS (positiveThreshold ε f) x),gradS (positiveThreshold ε f) x⟫ ≤ _
    rw [positiveThreshold_gradS hf hε,map_smul,real_inner_smul_left,real_inner_smul_right,
      ← mul_assoc,← pow_two]
    exact mul_le_of_le_one_left (hx.2.2.1 _) (positiveThreshold_coefficient_sq_le (f x) hε)
  have h2 : roundGradSq n u ≤ roundGradSq n f := by
    have hi (v : Amb n → ℝ) (hv : ContDiff ℝ ∞ v) :
        Integrable (fun x ↦ ‖gradS v x‖^2) (round n) :=
      (isotropic_round_stress hn).integrable ((contDiff_gradS hv).continuous.norm.pow 2)
    unfold roundGradSq
    apply integral_mono (hi u hU) (hi f hf)
    intro x
    change ‖gradS (positiveThreshold ε f) x‖^2 ≤ _
    rw [positiveThreshold_gradS hf hε,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (positiveThreshold_coefficient_sq_le (f x) hε)
  have h3 : massSq τ u ≤ (Real.sqrt (massSq τ f)+2*ε)^2 := by
    have hF0 : 0 ≤ massSq τ f := integral_nonneg (fun _ ↦ sq_nonneg _)
    have habs : (∫ x, |f x| ∂τ) ≤ Real.sqrt (massSq τ f) := by
      have ht := stress_integral_mul_abs_le hStress hf.continuous.abs
        (continuous_const (y := (1:ℝ)))
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at ht
      simpa [massSq,sq_abs] using ht
    unfold massSq
    let e := 2*ε
    have hI₁ : Integrable (fun x ↦ f x^2) τ := hStress.integrable (hf.continuous.pow 2)
    have hI₂ : Integrable (fun x ↦ 2*e*|f x|) τ := (hStress.integrable hf.continuous.abs).const_mul _
    have hI₃ : Integrable (fun _ : Amb n ↦ e^2) τ := integrable_const _
    calc
      _ ≤ ∫ x, f x^2 + 2*e*|f x| + e^2 ∂τ := by
        apply integral_mono (hStress.integrable (hU.continuous.pow 2)) ((hI₁.add hI₂).add hI₃)
        intro x
        have hB := positiveThreshold_bounds hε f x
        have hp' := add_nonneg (abs_nonneg (f x)) hε.le |>.trans hB.1
        have hsq := pow_le_pow_left₀ hp' hB.2 2
        change positiveThreshold ε f x^2 ≤ f x^2 + 2*(2*ε)*|f x| + (2*ε)^2
        nlinarith only [hsq,sq_abs (f x)]
      _ ≤ _ := by
        have hI₁₂ : Integrable (fun x ↦ f x^2 + 2*e*|f x|) τ := hI₁.add hI₂
        rw [integral_add hI₁₂ hI₃, integral_add hI₁ hI₂, integral_const_mul, integral_const]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        change massSq τ f + 2*e*(∫ x, |f x| ∂τ) + e^2 ≤ (Real.sqrt (massSq τ f)+e)^2
        have hh := mul_le_mul_of_nonneg_left habs (show 0 ≤ 2*e by positivity)
        nlinarith only [hh, Real.sq_sqrt hF0]
  let R := smoothFormNorm n ρ A s f
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR : R^2 = massSq τ f + energy τ A f + s * roundGradSq n f :=
    Real.sq_sqrt (by exact add_nonneg (add_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _))
      (hStress.energy_nonneg _)) (mul_nonneg hs (integral_nonneg (fun _ ↦ sq_nonneg _))))
  have hR' := (smoothFormNorm_bounds hp hs f).1
  have hV := mul_le_mul_of_nonneg_left h2 hs
  change smoothFormNorm n ρ A s u ≤ R + 2*ε
  unfold smoothFormNorm
  apply (Real.sqrt_le_iff).2
  constructor
  · linarith
  · have hM := mul_le_mul_of_nonneg_left hR' (show 0 ≤ 4*ε by positivity)
    have hM0 : 0 ≤ massSq τ f := integral_nonneg (fun _ ↦ sq_nonneg _)
    nlinarith only [h1,hV,h3,hR,Real.sq_sqrt hM0,hM]

end YauGap.Geometry
