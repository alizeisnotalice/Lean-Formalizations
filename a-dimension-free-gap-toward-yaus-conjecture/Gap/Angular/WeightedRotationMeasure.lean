module

public import Gap.Angular.SampleCoupling
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity

open Filter MeasureTheory

@[expose] public section

namespace YauGap

variable {X Γ : Type*} [MeasurableSpace X] [MeasurableSpace Γ]

/-- The actual density-weighted pair measure of one rotation acting on one
volume point. Both densities are evaluated on the endpoints. -/
noncomputable def weightedRotationMeasure (ω : Measure X) (L : Measure Γ)
    (R : Γ → X → X) (ρ : X → ℝ) : Measure (X × Γ) :=
  (ω.prod L).withDensity (fun p ↦ ENNReal.ofReal (ρ p.1 * ρ (R p.2 p.1)))

theorem integral_weightedRotationMeasure
    (ω : Measure X) (L : Measure Γ) (R : Γ → X → X) (ρ : X → ℝ)
    (hρ : Measurable ρ) (hR : Measurable (fun p : X × Γ ↦ R p.2 p.1))
    (hρ0 : ∀ x, 0 ≤ ρ x) (F : X × Γ → ℝ) :
    (∫ p, F p ∂weightedRotationMeasure ω L R ρ) =
      ∫ p, (ρ p.1 * ρ (R p.2 p.1)) * F p ∂ω.prod L := by
  unfold weightedRotationMeasure
  have hm : Measurable (fun p : X × Γ ↦ ENNReal.ofReal (ρ p.1 * ρ (R p.2 p.1))) :=
    ((hρ.comp measurable_fst).mul (hρ.comp hR)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) F]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [ENNReal.toReal_ofReal (mul_nonneg (hρ0 _) (hρ0 _)), smul_eq_mul]

/-- A bound for the weighted conditional movement row is the left Schur
moment bound against any squared input with finite weighted mass. -/
theorem weightedRotation_left_moment_le
    (ω : Measure X) (L : Measure Γ) [SFinite ω] [SFinite L]
    (R : Γ → X → X) (ρ : X → ℝ)
    (hρ : Measurable ρ) (hR : Measurable (fun p : X × Γ ↦ R p.2 p.1))
    (hρ0 : ∀ x, 0 ≤ ρ x) (error : X × Γ → ℝ) (F : X → ℝ) (M : ℝ)
    (hrow : ∀ᵐ x ∂ω, (∫ g, ρ (R g x) * error (x,g) ∂L) ≤ M)
    (hFi : Integrable (fun x ↦ ρ x * (F x)^2) ω)
    (hInt : Integrable (fun p : X × Γ ↦ ρ p.1 * ρ (R p.2 p.1) * ((F p.1)^2 * error p)) (ω.prod L)) :
    (∫ p, (F p.1)^2 * error p ∂weightedRotationMeasure ω L R ρ) ≤
      M * ∫ x, ρ x * (F x)^2 ∂ω := by
  rw [integral_weightedRotationMeasure ω L R ρ hρ hR hρ0, integral_prod _ hInt, ← integral_const_mul]
  apply integral_mono_ae hInt.integral_prod_left (hFi.const_mul M)
  filter_upwards [hrow] with x hx
  have hlin :
      (∫ g, ρ x * ρ (R g x) * ((F x)^2 * error (x,g)) ∂L) =
        (ρ x * (F x)^2) * (∫ g, ρ (R g x) * error (x,g) ∂L) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with g
    ring
  change (∫ g, ρ x * ρ (R g x) * ((F x)^2 * error (x,g)) ∂L) ≤ M * (ρ x * (F x)^2)
  rw [hlin, mul_comm M]
  exact mul_le_mul_of_nonneg_left hx (mul_nonneg (hρ0 _) (sq_nonneg _))

/-- The right Schur moment is the left moment after reversing a rotation
and switching the endpoints. This proof uses the actual product measure
and its density, with the angular movement averaged over labels. -/
theorem weightedRotation_right_moment_eq_left
    (ω : Measure X) (L : Measure Γ) [SFinite ω] [SFinite L]
    (R : Γ → X ≃ᵐ X) (inv : Γ ≃ᵐ Γ)
    (hpres : ∀ g, MeasurePreserving (R g) ω ω) (hinv : MeasurePreserving inv L L)
    (hback : ∀ g x, R (inv g) (R g x) = x)
    (ρ : X → ℝ) (hρ : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hR : Measurable (fun p : X × Γ ↦ R p.2 p.1))
    (error : X × Γ → ℝ) (hErr : ∀ x g, error (R g x, inv g) = error (x,g)) (F : X → ℝ)
    (hInt : Integrable (fun p : X × Γ ↦ ρ p.1 * ρ (R p.2 p.1) * ((F p.1)^2 * error p)) (ω.prod L))
    (hRev : Integrable (fun p : X × Γ ↦ ρ p.1 * ρ (R p.2 p.1) * ((F (R p.2 p.1))^2 * error p)) (ω.prod L)) :
    (∫ p, (F (R p.2 p.1))^2 * error p ∂weightedRotationMeasure ω L (fun g x ↦ R g x) ρ) =
      ∫ p, (F p.1)^2 * error p ∂weightedRotationMeasure ω L (fun g x ↦ R g x) ρ := by
  rw [integral_weightedRotationMeasure ω L _ ρ hρ hR hρ0,
    integral_weightedRotationMeasure ω L _ ρ hρ hR hρ0]
  have rev (x : X) (g : Γ) :
      ρ (R g x) * ρ (R (inv g) (R g x)) * (F (R g x)^2 * error (R g x, inv g)) =
        ρ x * ρ (R g x) * (F (R g x)^2 * error (x,g)) := by
    rw [hback, hErr, mul_comm (ρ (R g x))]
  have hRev' : Integrable
      (fun p : X × Γ ↦ ρ (R p.2 p.1) * ρ (R (inv p.2) (R p.2 p.1)) *
        (F (R p.2 p.1)^2 * error (R p.2 p.1, inv p.2))) (ω.prod L) :=
    hRev.congr (Eventually.of_forall fun p ↦ (rev p.1 p.2).symm)
  rw [← integral_rotation_reversal R inv hpres hinv hInt hRev']
  exact integral_congr_ae (Eventually.of_forall fun p ↦ (rev p.1 p.2).symm)

end YauGap
