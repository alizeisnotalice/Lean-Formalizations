module
public import Gap.Core.Smoothing.Peak
public import Gap.Core.Smoothing.Stationarity
public import Gap.Geometry.ChargeExtension

/-! # Adding round stress before dividing by the density -/

@[expose] public noncomputable section
open MeasureTheory YauGap.Geometry
open scoped ContDiff InnerProductSpace
namespace YauGap.Smoothing
variable {n k : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n} {δ : ℝ}

def density (τ : Measure (Amb n)) (k : ℕ) (δ : ℝ) (x : Amb n) : ℝ :=
  (rawMass τ k x + δ) / (total n k + δ)

def field (τ : Measure (Amb n)) (A : Amb n → End n) (k : ℕ) (δ : ℝ) (x : Amb n) : End n :=
  (rawMass τ k x + δ)⁻¹ • (rawTensor τ A k x + δ • isotropicStress x)

theorem smooth_isotropic (n : ℕ) : ContDiff ℝ ∞ (isotropicStress : Amb n → End n) :=
  contDiff_proj.const_smul _

theorem mass_add_pos (τ : Measure (Amb n)) (k : ℕ) (hd : 0 < δ) (x : Amb n) :
    0 < rawMass τ k x + δ := add_pos_of_nonneg_of_pos (rawMass_nonneg _ _ _) hd

theorem density_pos (hn : 0 < n) (τ : Measure (Amb n)) (k : ℕ) (hd : 0 < δ) (x : Amb n) :
    0 < density τ k δ x := div_pos (mass_add_pos _ _ hd _) (add_pos (total_pos hn _) hd)

theorem smooth_density (h : IsStress τ A) (k : ℕ) (δ : ℝ) : ContDiff ℝ ∞ (density τ k δ) :=
  ((smooth_rawMass h k).add contDiff_const).div_const _

theorem smooth_field (h : IsStress τ A) (k : ℕ) (hd : 0 < δ) :
    ContDiff ℝ ∞ (field τ A k δ) :=
  (((smooth_rawMass h k).add contDiff_const).inv (fun x => (mass_add_pos τ k hd x).ne')).smul
    ((smooth_rawTensor h k).add ((smooth_isotropic n).const_smul δ))

theorem field_admissible (hn : 0 < n) (h : IsStress τ A) (k : ℕ) (hd : 0 < δ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : Admissible x (field τ A k δ x) :=
  ((raw_cone h k hx).add
    (Cone.of_admissible (isotropicStress_admissible hn hx) hd.le)).normalize (mass_add_pos τ k hd x)

theorem isotropic_strict (hn : 0 < n) {x u : Amb n} (hu : ⟪u,x⟫_ℝ = 0) (hu0 : u ≠ 0) :
    0 < ⟪isotropicStress x u, u⟫_ℝ := by
  rw [isotropicStress, smul_apply, proj_apply, real_inner_comm u x, hu,
    zero_smul, smul_zero, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hu0))

theorem field_strict (hn : 0 < n) (h : IsStress τ A) (k : ℕ) (hd : 0 < δ)
    {x u : Amb n} (hx : ‖x‖ = Real.sqrt n) (hu : ⟪u,x⟫_ℝ = 0) (hu0 : u ≠ 0) :
    0 < ⟪field τ A k δ x u,u⟫_ℝ := by
  rw [field, smul_apply, add_apply, smul_apply, real_inner_smul_left, inner_add_left,
    real_inner_smul_left]
  exact mul_pos (inv_pos.mpr (mass_add_pos _ _ hd _))
    (add_pos_of_nonneg_of_pos ((raw_cone h k hx).2.2.1 u) (mul_pos hd (isotropic_strict hn hu hu0)))

theorem weighted_eq {ρ : Amb n → ℝ} (hc : Continuous ρ) (hp : ∀ x, 0 < ρ x) (f : Amb n → ℝ) :
    (∫ y, f y ∂weighted ρ) = ∫ y, ρ y * f y ∂round n := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal (hp _).le, smul_eq_mul]

theorem mass_formula (hn : 0 < n) (h : IsStress τ A) (k : ℕ) (hd : 0 < δ)
    {f : Amb n → ℝ} (hf : Continuous f) :
    (∫ y, f y ∂weighted (density τ k δ)) =
      ((∫ y, rawMass τ k y * f y ∂round n) + δ * ∫ y, f y ∂round n) / (total n k + δ) := by
  rw [weighted_eq (smooth_density h k δ).continuous (density_pos hn τ k hd)]
  simp only [density, div_mul_eq_mul_div, add_mul, integral_div]
  have hi : Integrable (fun y => rawMass τ k y * f y) (round n) :=
    (round_param n).integrable ((smooth_rawMass h k).continuous.mul hf)
  rw [integral_add hi (((round_param n).integrable hf).const_mul δ), integral_const_mul]

theorem field_formula (hn : 0 < n) (h : IsStress τ A) (k : ℕ) (hd : 0 < δ)
    {f : Amb n → End n →L[ℝ] ℝ} (hf : Continuous f) :
    (∫ y, f y (field τ A k δ y) ∂weighted (density τ k δ)) =
      ((∫ y, f y (rawTensor τ A k y) ∂round n) +
        δ * ∫ y, f y (isotropicStress y) ∂round n) / (total n k + δ) := by
  rw [weighted_eq (smooth_density h k δ).continuous (density_pos hn τ k hd)]
  have he (y : Amb n) : density τ k δ y * f y (field τ A k δ y) =
      (f y (rawTensor τ A k y) + δ * f y (isotropicStress y)) / (total n k + δ) := by
    rw [density, field, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div,
      mul_inv_cancel_left₀ (mass_add_pos τ k hd y).ne']
  simp only [he, integral_div]
  rw [integral_add ((round_param n).integrable (hf.clm_apply (smooth_rawTensor h k).continuous))
    (((round_param n).integrable (hf.clm_apply (smooth_isotropic n).continuous)).const_mul δ),
    integral_const_mul]


theorem density_probability (hn : 0 < n) (h : IsStress τ A) (k : ℕ) (hd : 0 < δ) :
    IsProbabilityMeasure (weighted (density τ k δ)) := by
  have hi : Integrable (density τ k δ) (round n) :=
    (round_param n).integrable (smooth_density h k δ).continuous
  have hp : 0 ≤ᵐ[round n] density τ k δ :=
    ae_of_all _ fun x => (density_pos hn τ k hd x).le
  constructor
  rw [weighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hp]
  simp only [density, integral_div]
  rw [integral_add ((round_param n).integrable (smooth_rawMass h k).continuous) (integrable_const δ),
    integral_rawMass hn h k, integral_const, probReal_univ, one_smul,
    div_self (add_pos (total_pos hn k) hd).ne', ENNReal.ofReal_one]

/-- A true smooth, positive, normalized stationary pair for each degree and positive mixing mass. -/
theorem smoothPair (hn : 0 < n) (h : IsStress τ A) (k : ℕ) (hd : 0 < δ) :
    SmoothPair (density τ k δ) (field τ A k δ) := by
  have hs : ∀ᵐ x ∂weighted (density τ k δ), ‖x‖ = Real.sqrt n :=
    (round_support n).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hB := smooth_field h k hd
  refine ⟨smooth_density h k δ, hB,
    ⟨density_probability hn h k hd, hs, hB.continuous.aestronglyMeasurable,
      hs.mono (fun x hx => field_admissible hn h k hd hx), ?_⟩, ?_⟩
  · intro Y hY ht
    have h0 : (∫ y, divProbe Y y (isotropicStress y) ∂round n) = 0 :=
      (isotropic_round_stress hn).2.2.2.2 _ hY ht
    change (∫ y, divProbe Y y (field τ A k δ y) ∂weighted (density τ k δ)) = 0
    rw [field_formula hn h k hd (continuous_divProbe hY), raw_stationary hn h k hY ht, h0,
      mul_zero, add_zero, zero_div]
  · intro x hx
    exact ⟨density_pos hn _ _ hd x, field_admissible hn h k hd hx,
      fun _ hu hu0 => field_strict hn h k hd hx hu hu0⟩

end YauGap.Smoothing
