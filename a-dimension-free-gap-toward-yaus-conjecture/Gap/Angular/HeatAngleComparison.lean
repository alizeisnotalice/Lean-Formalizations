module

public import Gap.Angular.RoundAnglePairing
public import Gap.Angular.RoundAngleL2

open Metric MeasureTheory Filter

@[expose] public section

namespace YauGap.RoundNormal

variable {Γ H : Type*} [Group Γ] [MeasurableSpace Γ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
variable [FiniteDimensional ℝ H] [Nontrivial H] [SecondCountableTopology H]

local notation "S" => sphere (0 : H) 1

omit [Nontrivial H] [SecondCountableTopology H] in
theorem pairMeasure_congr_on_radius (L : HalfTimeRotationLaw Γ H) (ρ σ : H → ℝ) {r t : ℝ}
    (hEq : ∀ x, ‖x‖ = |r| → ρ x = σ x) :
    pairMeasure L ρ r t = pairMeasure L σ r t := by
  unfold pairMeasure weightedRotationMeasure
  apply withDensity_congr_ae
  filter_upwards [] with a
  have hh (x : S) : ‖r • x.val‖ = |r| := by
    have hx : ‖x.val‖ = 1 := by simpa only [mem_sphere_iff_norm, sub_zero] using x.property
    rw [norm_smul, hx, mul_one, Real.norm_eq_abs]
  rw [hEq _ (hh _), hEq _ (hh _)]

variable [MeasurableMul₂ Γ] {n : ℕ}

local notation "Sₙ" => sphere (0 : Amb n) 1
local notation "ωₙ" => Rotation.sphericalProbability (Amb n)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [FiniteDimensional ℝ H] [Nontrivial H] [SecondCountableTopology H] in
/-- The scale and angle estimate of Lemma 6.1 on the actual sphere of radius
`sqrt n` for a smooth stationary stress. The supplied rotation law must be
identified with the rotation heat. Its first moment is the exact spherical
coordinate heat moment and its density bound is the one in the original lemma. -/
theorem angular_comparison_smoothPair_of_rotation_heat
    (L : HalfTimeRotationLaw Γ (Amb n)) (inv : Γ ≃ᵐ Γ) {t T κ : ℝ} (ht : 0 < t)
    (hinv : MeasurePreserving inv (L.law t) (L.law t))
    (hInv : ∀ g, L.rotation (inv g) = (L.rotation g).symm)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hn : 2 ≤ n)
    (hκ : 0 ≤ κ) (htT : t ≤ T)
    (hK : ∀ u, 0 < u → u ≤ T → ∀ y, ‖y‖ = Real.sqrt n →
      (∫ g, ρ (L.rotation g y) ∂L.law u) ≤ κ / Real.sqrt u)
    (hCoord : ∀ u, 0 < u → u ≤ T → ∀ w, ‖w‖ = 1 →
      (∫ g, inner ℝ (L.rotation g w) w ∂L.law u) =
        Real.exp (-(((n : ℝ) + 1) / (n : ℝ) * u)))
    (F G : Sₙ → ℝ) (hmF : Measurable F) (hmG : Measurable G)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hFR : Integrable (fun x : Sₙ ↦ ρ (radial n x) * F x ^ 2) ωₙ)
    (hGR : Integrable (fun x : Sₙ ↦ ρ (radial n x) * G x ^ 2) ωₙ) :
    ∃ (p : Sₙ → Fin (n+2) → ℝ) (ν : Sₙ → Fin (n+2) → Amb n)
      (hν : ∀ x i, ‖ν x i‖ = 1 ∧ inner ℝ x.val (ν x i) = 0),
      (∀ i, Measurable (p · i) ∧ Measurable (ν · i)) ∧
      (∀ x i, 0 ≤ p x i) ∧ (∀ x, (∑ i, p x i) = 1) ∧
      (∀ x, (∑ i, p x i • InnerProductSpace.rankOne ℝ (ν x i) (ν x i)) =
        complement A (radial n x)) ∧
      (∫ a, F a.1 * G (L.roundRotation a.2 a.1) * exteriorAngle L p ν hν a
          ∂pairMeasure L ρ (Real.sqrt n) t) ≤
        2 * (∫ a, F a.1 * G (L.roundRotation a.2 a.1) * rotationAngle L p ν hν a
          ∂pairMeasure L ρ (Real.sqrt n) t) +
        2880 * κ * Real.sqrt t *
          Real.sqrt (∫ x : Sₙ, ρ (radial n x) * F x^2 ∂ωₙ) *
          Real.sqrt (∫ x : Sₙ, ρ (radial n x) * G x^2 ∂ωₙ) := by
  have hn0 : 0 < n := by omega
  have hρ := h.1.continuous
  have hρPos (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ ρ x := (h.2.2.2 x hx).1.le
  obtain ⟨σ, Λ, hmσ, hσ, hEq⟩ := exists_bounded_density_extension ρ hρ (Real.sqrt n) hρPos
  obtain ⟨p, ν, hpm, hν, hp, hpMass, hmoment⟩ := smoothPair_normal_sampling_unitSphere hn0 h
  refine ⟨p, ν, hν, hpm, hp, hpMass, hmoment, ?_⟩
  have hKσ : ∀ u, 0 < u → u ≤ T → ∀ y, ‖y‖ = |Real.sqrt n| →
      (∫ g, σ (L.rotation g y) ∂L.law u) ≤ κ / Real.sqrt u := by
    intro u hu huT y hy
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hy
    have he : (∫ g, σ (L.rotation g y) ∂L.law u) = ∫ g, ρ (L.rotation g y) ∂L.law u := by
      apply integral_congr_ae
      filter_upwards [] with g
      exact hEq _ (by simpa using hy)
    rw [he]
    exact hK u hu huT y hy
  have hD : ∀ u, 0 < u → u ≤ T → ∀ w : Amb n, ‖w‖ = 1 →
      (∫ g, ‖L.rotation g w - w‖^2 ∂L.law u) ≤ 3 * u := by
    intro u hu huT w hw
    have hu1 := L.displacement_le_of_coordinate_moment hu hw (hCoord u hu huT w hw)
    have hnn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrate : 2 * (((n : ℝ) + 1) / (n : ℝ)) ≤ 3 := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity : 0 < (n : ℝ))).2 (by linarith)
    exact hu1.trans (mul_le_mul_of_nonneg_right hrate hu.le)
  have hFσ : Integrable (fun x : Sₙ ↦ σ (radial n x) * F x ^2) ωₙ :=
    hFR.congr (Eventually.of_forall fun x ↦ congrArg (fun a : ℝ ↦ a * F x^2) (hEq _ (norm_radial x)).symm)
  have hGσ : Integrable (fun x : Sₙ ↦ σ (radial n x) * G x ^2) ωₙ :=
    hGR.congr (Eventually.of_forall fun x ↦ congrArg (fun a : ℝ ↦ a * G x^2) (hEq _ (norm_radial x)).symm)
  have hcomp := angular_comparison_round_L2 L inv ht hinv hInv σ hmσ.measurable Λ
    (Real.sqrt n) κ 3 T (fun y ↦ (hσ y).1) (fun y ↦ (hσ y).2) hκ (by norm_num)
    hKσ hD htT p ν hν hp hpMass (fun i ↦ (hpm i).1) (fun i ↦ (hpm i).2)
    F G hmF hmG hF0 hG0 hFσ hGσ
  rw [pairMeasure_congr_on_radius L σ ρ (fun x hx ↦ hEq x
    (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at hx))] at hcomp
  have hEqSphere (x : Sₙ) : σ (Real.sqrt n • x.val) = ρ (radial n x) :=
    hEq _ (norm_radial x)
  simp_rw [hEqSphere] at hcomp
  convert hcomp using 1; ring

end YauGap.RoundNormal
