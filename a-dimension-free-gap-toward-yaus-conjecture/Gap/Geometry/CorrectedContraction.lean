module

public import Gap.Geometry.ChargeExtension

/-! # Resolvent cross terms and contractions from the corrected Hessian square -/

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem energy_sum (h : SmoothPair ρ A) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    energy (weighted ρ) A (f + g) =
      energy (weighted ρ) A f + 2 * mixedEnergy (weighted ρ) A f g + energy (weighted ρ) A g := by
  let τ := weighted ρ
  have hτ : IsStress τ A := h.2.2.1
  have hmix : Integrable (fun x => ⟪A x (gradient f x), gradient g x⟫_ℝ) τ :=
    hτ.integrable ((h.2.1.continuous.clm_apply (contDiff_gradient hf).continuous).inner
      (contDiff_gradient hg).continuous)
  have heq : (fun x => ⟪A x (gradient (f + g) x), gradient (f + g) x⟫_ℝ) =ᵐ[τ]
      fun x => ⟪A x (gradient f x), gradient f x⟫_ℝ +
        2 * ⟪A x (gradient f x), gradient g x⟫_ℝ + ⟪A x (gradient g x), gradient g x⟫_ℝ := by
    filter_upwards [hτ.2.2.2.1] with x hx
    have hgrad : gradient (f + g) x = gradient f x + gradient g x := by
      rw [gradient, fderiv_add (hf.differentiable (by simp) x)
        (hg.differentiable (by simp) x), map_add]
      rfl
    have hsym := (hx.2.1 (gradient g x) (gradient f x)).trans (real_inner_comm _ _)
    simp only [hgrad, map_add, inner_add_left, inner_add_right, hsym]
    ring
  have hi := hτ.energy_integrable hf
  have hj := hτ.energy_integrable hg
  have hk := hmix.const_mul 2
  have hsum : Integrable (fun x => ⟪A x (gradient f x), gradient f x⟫_ℝ +
        2 * ⟪A x (gradient f x), gradient g x⟫_ℝ) τ := hi.add hk
  unfold energy mixedEnergy
  rw [integral_congr_ae heq, integral_add hsum hj, integral_add hi hk,
    integral_const_mul]

private theorem mass_sum (h : SmoothPair ρ A) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    massSq (weighted ρ) (f + g) =
      massSq (weighted ρ) f + 2 * (∫ x, f x * g x ∂weighted ρ) + massSq (weighted ρ) g := by
  have hτ := h.2.2.1
  have heq (x : Amb n) : (f x + g x) ^ 2 = f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by ring
  have hi : Integrable (fun x => f x ^ 2) (weighted ρ) := hτ.integrable (hf.continuous.pow 2)
  have hj : Integrable (fun x => g x ^ 2) (weighted ρ) := hτ.integrable (hg.continuous.pow 2)
  have hl : Integrable (fun x => f x * g x) (weighted ρ) :=
    hτ.integrable (hf.continuous.mul hg.continuous)
  have hk := hl.const_mul 2
  have hsum : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) (weighted ρ) := hi.add hk
  simp only [massSq, Pi.add_apply, heq]
  rw [integral_add hsum hj, integral_add hi hk, integral_const_mul]

private theorem charge_mass_cross (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * g x = -s * lapS f x) :
    (∫ x, f x * g x ∂weighted ρ) = s * ∫ x, ‖gradS f x‖ ^ 2 ∂round n := by
  rw [weighted_integral_eq_mul h]
  have heq : (fun x => ρ x * (f x * g x)) =ᵐ[round n]
      fun x => (-s) * (f x * lapS f x) := by
    filter_upwards [round_support n] with x hx
    rw [mul_left_comm (ρ x), hg x hx]
    ring
  rw [integral_congr_ae heq, integral_const_mul]
  have he := round_green hn hf hf
  simp only [real_inner_self_eq_norm_sq] at he
  rw [he]
  ring

/-- On a smooth resolvent decomposition, both projections contract squared mass
and Dirichlet energy. This result uses no spectral existence premise. -/
theorem corrected_energy_mass_contract (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hgSmooth : ContDiff ℝ ∞ g)
    (hg : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * g x = -s * lapS f x) :
    (energy (weighted ρ) A f ≤ energy (weighted ρ) A (f + g) ∧
      energy (weighted ρ) A g ≤ energy (weighted ρ) A (f + g)) ∧
    massSq (weighted ρ) f ≤ massSq (weighted ρ) (f + g) ∧
      massSq (weighted ρ) g ≤ massSq (weighted ρ) (f + g) := by
  have hsq := corrected_square hn h hs hf hgSmooth hg
  have hD := normalDefect_nonneg hn h g
  have hZ : 0 ≤ ∫ x, hsSq (correctedTensor ρ A s f g x) ∂round n :=
    integral_nonneg fun _ => sq_nonneg _
  have hc0 : 0 ≤ ∫ x, ‖gradS f x‖ ^ 2 ∂round n := integral_nonneg fun _ => sq_nonneg _
  have hCov := chargeCovariance_eq_gradient hn h hf hgSmooth hg
  have hCov0 := hCov.symm ▸ mul_nonneg hs.le hc0
  have hB : 0 ≤ mixedEnergy (weighted ρ) A f g - stressCovariance (weighted ρ) f g / 2 :=
    nonneg_of_mul_nonneg_right (hsq ▸ add_nonneg hZ hD) (by positivity)
  have hE0 : 0 ≤ mixedEnergy (weighted ρ) A f g := by linarith
  have hM0 : 0 ≤ ∫ x, f x * g x ∂weighted ρ := by
    rw [charge_mass_cross hn h hf hg]
    positivity
  exact ⟨contraction_of_cross_nonneg _ _ _ _ (h.2.2.1.energy_nonneg f)
    (h.2.2.1.energy_nonneg g) hE0 (energy_sum h hf hgSmooth),
    contraction_of_cross_nonneg _ _ _ _ (massSq_nonneg _ _) (massSq_nonneg _ _) hM0
      (mass_sum h hf hgSmooth)⟩

/-- The defect cross term is nonnegative for the actual corrected-charge decomposition. -/
theorem corrected_defect_cross_nonneg (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hgSmooth : ContDiff ℝ ∞ g)
    (hg : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * g x = -s * lapS f x) :
    0 ≤ mixedEnergy (weighted ρ) A f g - stressCovariance (weighted ρ) f g / 2 := by
  have hsq := corrected_square hn h hs hf hgSmooth hg
  have hD := normalDefect_nonneg hn h g
  have hZ : 0 ≤ ∫ x, hsSq (correctedTensor ρ A s f g x) ∂round n :=
    integral_nonneg fun _ => sq_nonneg _
  exact nonneg_of_mul_nonneg_right (hsq ▸ add_nonneg hZ hD) (by positivity)

/-- Every smooth stress eigenfunction with positive round gradient energy has
eigenvalue at least one half. -/
theorem half_le_of_smooth_stress_eigenfunction
    (hn : 0 < n) (h : SmoothPair ρ A) {eigenvalue : ℝ} {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (heigenvalue : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → Lop A f x = eigenvalue * f x)
    (hpos : 0 < ∫ x, ‖gradS f x‖ ^ 2 ∂round n) :
    (1 / 2 : ℝ) ≤ eigenvalue := by
  obtain ⟨g, hgs, hg⟩ := exists_smooth_charge h 1 hf
  have he := corrected_defect_cross_nonneg hn h zero_lt_one hf hgs hg
  have hMix : mixedEnergy (weighted ρ) A f g =
      eigenvalue * ∫ x, f x * g x ∂weighted ρ := by
    rw [mixedEnergy_eq_integral_Lop hn h hf hgs, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h.2.2.1.2.1] with x hx
    rw [heigenvalue x hx]
    ring
  rw [hMix, charge_mass_cross hn h hf hg, chargeCovariance_eq_gradient hn h hf hgs hg,
    one_mul] at he
  exact le_of_not_gt fun hlt => by
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos
    linarith

end YauGap.Geometry
