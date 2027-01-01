module

public import Gap.Geometry.RoundGreen
public import Gap.Geometry.CorrectedContraction
public import Gap.Selection.StressGenerator

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter InnerProductSpace MeasureTheory
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

theorem round_laplacian_product (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    lapS (f * g) x = f x * lapS g x + g x * lapS f x +
      2 * ⟪gradS f x, gradS g x⟫_ℝ := by
  let a := (n : ℝ) / ((n : ℝ) + 1)
  have ha : 0 < a := div_pos (by exact_mod_cast hn) (by positivity)
  have hh := Selection.stress_generator_product hf hg x
    (Geometry.isotropicStress_admissible hn hx)
  have hinner : ⟪Geometry.isotropicStress x (gradient f x), gradient g x⟫_ℝ =
      a * ⟪gradS f x, gradS g x⟫_ℝ := by
    change ⟪a • proj x (gradient f x), gradient g x⟫_ℝ = _
    rw [real_inner_smul_left, Geometry.inner_proj_both hn hx]
    rfl
  rw [Geometry.isotropic_Lop hn hx, Geometry.isotropic_Lop hn hx,
    Geometry.isotropic_Lop hn hx, hinner] at hh
  apply mul_left_cancel₀ ha.ne'
  change -(a * lapS (f * g) x) =
    f x * -(a * lapS g x) + g x * -(a * lapS f x) -
      2 * (a * ⟪gradS f x, gradS g x⟫_ℝ) at hh
  linear_combination -hh

theorem round_laplacian_add {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lapS (f + g) = lapS f + lapS g := by
  funext x
  change LinearMap.trace ℝ _ (hessS (f + g) x).toLinearMap =
    LinearMap.trace ℝ _ (hessS f x).toLinearMap + LinearMap.trace ℝ _ (hessS g x).toLinearMap
  simp only [Moving.hessS_add hf hg, Pi.add_apply, ContinuousLinearMap.toLinearMap_add, map_add]

theorem round_laplacian_smul {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    lapS (c • f) = c • lapS f := by
  funext x
  change LinearMap.trace ℝ _ (hessS (c • f) x).toLinearMap =
    c * LinearMap.trace ℝ _ (hessS f x).toLinearMap
  simp only [Moving.hessS_smul c hf, Pi.smul_apply, ContinuousLinearMap.toLinearMap_smul,
    map_smul, smul_eq_mul]

theorem round_laplacian_sub {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lapS (f - g) = lapS f - lapS g := by
  rw [sub_eq_add_neg, round_laplacian_add (g := -g) hf hg.neg, sub_eq_add_neg]
  rw [← neg_one_smul ℝ g, round_laplacian_smul hg, neg_one_smul]

theorem round_gradient_sub {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gradS (f - g) = gradS f - gradS g := by
  rw [sub_eq_add_neg, Moving.gradS_add (g := -g) hf hg.neg, sub_eq_add_neg]
  rw [← neg_one_smul ℝ g, Moving.gradS_smul (-1) hg, neg_one_smul]

/-- Exact identity used to control the second marker error in (P:19), on the
actual round sphere of radius `√n`. The equation of the resolvent is written
as `ρ e = δs ΔF` with `e = F - w`. -/
theorem round_resolvent_residual_identity
    (hn : 0 < n) {F w : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) (hw : ContDiff ℝ ∞ w)
    {ρ δ s : ℝ} {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hEquation : ρ * (F x - w x) = δ * s * lapS F x) :
    let e := F - w
    ρ * e x ^ 2 = δ * s *
      (lapS (fun y => e y ^ 2 / 2) x - ‖gradS e x‖ ^ 2 + e x * lapS w x) := by
  let e := F - w
  have he : ContDiff ℝ ∞ e := hF.sub hw
  change ρ * e x ^ 2 = δ * s *
    (lapS (fun y => e y ^ 2 / 2) x - ‖gradS e x‖ ^ 2 + e x * lapS w x)
  have hsq : (fun y => e y ^ 2 / 2) = (1 / 2 : ℝ) • (e * e) := by
    funext y
    change e y ^ 2 / 2 = (1 / 2 : ℝ) * (e y * e y)
    ring
  rw [hsq, round_laplacian_smul (f := e * e) (he.mul he), Pi.smul_apply, smul_eq_mul,
    round_laplacian_product hn he he hx, real_inner_self_eq_norm_sq]
  have hlap : lapS e x = lapS F x - lapS w x := by
    change lapS (F - w) x = _
    rw [round_laplacian_sub hF hw]
    rfl
  rw [hlap]
  change ρ * e x = δ * s * lapS F x at hEquation
  linear_combination (e x) * hEquation

/-- Pairing the physical weighted-resolvent equation with its residual
identifies the mass with the round-gradient pairing. -/
theorem round_resolvent_residual_mass_identity
    (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n} (hp : SmoothPair ρ A)
    {F w : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) (hw : ContDiff ℝ ∞ w)
    {δ s : ℝ}
    (hEquation : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      ρ x * (F x - w x) = δ * s * lapS F x) :
    massSq (weighted ρ) (F - w) =
      (δ * s) * ∫ x, -⟪gradS F x, gradS (F - w) x⟫_ℝ ∂round n := by
  let e := F - w
  have he : ContDiff ℝ ∞ e := hF.sub hw
  have hEq : (fun x => ρ x * (e x ^ 2)) =ᵐ[round n] fun x => (δ * s) * (e x * lapS F x) :=
    (round_support n).mono fun x hx => by
      have h := hEquation x hx
      change ρ x * e x = δ * s * lapS F x at h
      linear_combination (e x) * h
  have hGreen := Geometry.round_green hn hF he
  rw [massSq, Geometry.weighted_integral_eq_mul hp, integral_congr_ae hEq,
    integral_const_mul, integral_neg, hGreen, neg_neg]

/-- The mass-norm part of (P:18) for the actual weighted resolvent. This
proof needs only the equation on the sphere and the round Green identity. -/
theorem round_resolvent_residual_mass_bound
    (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n} (hp : SmoothPair ρ A)
    {F w : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) (hw : ContDiff ℝ ∞ w)
    {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (hEquation : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      ρ x * (F x - w x) = δ * s * lapS F x) :
    massSq (weighted ρ) (F - w) ≤ δ * s / 4 * ∫ x, ‖gradS w x‖ ^ 2 ∂round n := by
  let e := F - w
  have he : ContDiff ℝ ∞ e := hF.sub hw
  have hmass := round_resolvent_residual_mass_identity hn hp hF hw hEquation
  have hpoint (x : Amb n) : -⟪gradS F x, gradS e x⟫_ℝ ≤ 1 / 4 * ‖gradS w x‖ ^ 2 := by
    change -⟪gradS F x, gradS (F - w) x⟫_ℝ ≤ _
    rw [round_gradient_sub hF hw, Pi.sub_apply, inner_sub_right, real_inner_self_eq_norm_sq]
    have hh := sq_nonneg ‖gradS F x - (1 / 2 : ℝ) • gradS w x‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hh
    linarith
  have hIntegrable :
      Integrable (fun x => -⟪gradS F x, gradS e x⟫_ℝ) (round n) :=
    (Geometry.isotropic_round_stress hn).integrable
      (((Geometry.contDiff_gradS hF).continuous.inner
        (Geometry.contDiff_gradS he).continuous).neg)
  have hW : Integrable (fun x => ‖gradS w x‖ ^ 2) (round n) :=
    (Geometry.isotropic_round_stress hn).integrable
      ((Geometry.contDiff_gradS hw).continuous.norm.pow 2)
  have hi := integral_mono hIntegrable (hW.const_mul (1 / 4 : ℝ)) hpoint
  rw [integral_const_mul] at hi
  calc
    massSq (weighted ρ) (F - w) = (δ * s) * ∫ x, -⟪gradS F x, gradS e x⟫_ℝ ∂round n :=
      hmass
    _ ≤ (δ * s) * ((1 / 4 : ℝ) * ∫ x, ‖gradS w x‖ ^ 2 ∂round n) :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg hδ hs)
    _ = δ * s / 4 * ∫ x, ‖gradS w x‖ ^ 2 ∂round n := by ring

/-- The actual round-gradient seminorm contracts under the weighted scalar
resolvent, as used in (P:11) and (P:18). -/
theorem round_resolvent_gradient_contraction
    (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n} (hp : SmoothPair ρ A)
    {F w : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) (hw : ContDiff ℝ ∞ w)
    {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hEquation : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      ρ x * (F x - w x) = δ * s * lapS F x) :
    (∫ x, ‖gradS F x‖ ^ 2 ∂round n) ≤ ∫ x, ‖gradS w x‖ ^ 2 ∂round n := by
  have hMass := round_resolvent_residual_mass_identity hn hp hF hw hEquation
  have hCross : 0 ≤ ∫ x, -⟪gradS F x, gradS (F - w) x⟫_ℝ ∂round n :=
    nonneg_of_mul_nonneg_right (hMass ▸ massSq_nonneg _ _) (mul_pos hδ hs)
  have hpoint (x : Amb n) :
      -⟪gradS F x, gradS (F - w) x⟫_ℝ ≤ (‖gradS w x‖ ^ 2 - ‖gradS F x‖ ^ 2) / 2 := by
    rw [round_gradient_sub hF hw, Pi.sub_apply, inner_sub_right, real_inner_self_eq_norm_sq]
    have hh := sq_nonneg ‖gradS F x - gradS w x‖
    rw [norm_sub_sq_real] at hh
    linarith
  have hRound := Geometry.isotropic_round_stress hn
  have hi : Integrable (fun x => -⟪gradS F x, gradS (F - w) x⟫_ℝ) (round n) := hRound.integrable
    (((Geometry.contDiff_gradS hF).continuous.inner
      (Geometry.contDiff_gradS (hF.sub hw)).continuous).neg)
  have hF2 : Integrable (fun x => ‖gradS F x‖ ^ 2) (round n) :=
    hRound.integrable ((Geometry.contDiff_gradS hF).continuous.norm.pow 2)
  have hW2 : Integrable (fun x => ‖gradS w x‖ ^ 2) (round n) :=
    hRound.integrable ((Geometry.contDiff_gradS hw).continuous.norm.pow 2)
  have hbound := integral_mono hi ((hW2.sub hF2).div_const 2) hpoint
  rw [integral_div] at hbound
  change (∫ x, -⟪gradS F x, gradS (F - w) x⟫_ℝ ∂round n) ≤
    (∫ x, ‖gradS w x‖ ^ 2 - ‖gradS F x‖ ^ 2 ∂round n) / 2 at hbound
  rw [integral_sub hW2 hF2] at hbound
  linarith

/-- The intrinsic mass and energy contractions for the same smooth physical
resolvent and its complement. -/
theorem round_resolvent_intrinsic_contractions
    (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n} (hp : SmoothPair ρ A)
    {F w : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) (hw : ContDiff ℝ ∞ w)
    {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hEquation : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      ρ x * (F x - w x) = δ * s * lapS F x) :
    (energy (weighted ρ) A F ≤ energy (weighted ρ) A w ∧
      energy (weighted ρ) A (w - F) ≤ energy (weighted ρ) A w) ∧
    massSq (weighted ρ) F ≤ massSq (weighted ρ) w ∧
      massSq (weighted ρ) (w - F) ≤ massSq (weighted ρ) w := by
  have hEq (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
      ρ x * (w - F) x = -(δ * s) * lapS F x := by
    change ρ x * (w x - F x) = _
    linear_combination -(hEquation x hx)
  have h := Geometry.corrected_energy_mass_contract hn hp (mul_pos hδ hs) hF
    (g := w - F) (hw.sub hF) hEq
  have hSplit : F + (w - F) = w := by abel
  rwa [hSplit] at h

/-- The corrected-tensor and normal-defect part of (P:18). The residual's
precursor is `-δ F`, at the same physical scale `s`. -/
theorem round_resolvent_residual_corrected_bound
    (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n} (hp : SmoothPair ρ A)
    {F w : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) (hw : ContDiff ℝ ∞ w)
    {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s)
    (hEquation : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      ρ x * (F x - w x) = δ * s * lapS F x) :
    (∫ x, Geometry.hsSq (Geometry.correctedTensor ρ A s ((-δ) • F) (F - w) x) ∂round n) +
      Geometry.normalDefect ρ A (F - w) ≤ δ * s * energy (weighted ρ) A w := by
  let e := F - w
  let g := w - F
  let V := (-δ) • F
  have he : ContDiff ℝ ∞ e := hF.sub hw
  have hg : ContDiff ℝ ∞ g := hw.sub hF
  have hV : ContDiff ℝ ∞ V := hF.const_smul (-δ)
  have hCharge (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
      ρ x * e x = -s * lapS V x := by
    change ρ x * (F x - w x) = -s * lapS ((-δ) • F) x
    rw [round_laplacian_smul hF, hEquation x hx, Pi.smul_apply, smul_eq_mul]
    ring
  have hCov : 0 ≤ Geometry.stressCovariance (weighted ρ) V e := by
    rw [Geometry.chargeCovariance_eq_gradient hn hp hV he hCharge]
    exact mul_nonneg hs.le (integral_nonneg fun _ => sq_nonneg _)
  have hSplit : F + g = w := by dsimp [g]; abel
  have hExpanded := Geometry.energy_sum hp hF hg
  rw [hSplit] at hExpanded
  have hMixedBound : 2 * Geometry.mixedEnergy (weighted ρ) A F g ≤ energy (weighted ρ) A w := by
    linarith [hp.2.2.1.energy_nonneg F, hp.2.2.1.energy_nonneg g]
  have hMixed :
      Geometry.mixedEnergy (weighted ρ) A V e = δ * Geometry.mixedEnergy (weighted ρ) A F g := by
    rw [Geometry.mixedEnergy, Geometry.mixedEnergy, ← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    have hgradV : gradient V x = (-δ) • gradient F x := by
      unfold V gradient
      rw [fderiv_const_smul (hF.differentiable (by simp) x), map_smul]
    have hgradE : gradient e x = -gradient g x := by
      unfold e g gradient
      rw [fderiv_sub (hF.differentiable (by simp) x) (hw.differentiable (by simp) x),
        fderiv_sub (hw.differentiable (by simp) x) (hF.differentiable (by simp) x),
        map_sub, map_sub, neg_sub]
    change ⟪A x (gradient V x), gradient e x⟫_ℝ = δ * ⟪A x (gradient F x), gradient g x⟫_ℝ
    rw [hgradV, hgradE, map_smul, real_inner_smul_left, inner_neg_right]
    ring
  change (∫ x, Geometry.hsSq (Geometry.correctedTensor ρ A s V e x) ∂round n) +
    Geometry.normalDefect ρ A e ≤ _
  rw [Geometry.corrected_square hn hp hs hV he hCharge, hMixed]
  calc
    2 * s * (δ * Geometry.mixedEnergy (weighted ρ) A F g -
      Geometry.stressCovariance (weighted ρ) V e / 2) ≤
        2 * s * (δ * Geometry.mixedEnergy (weighted ρ) A F g) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (δ * s) * (2 * Geometry.mixedEnergy (weighted ρ) A F g) := by ring
    _ ≤ δ * s * energy (weighted ρ) A w := mul_le_mul_of_nonneg_left hMixedBound (by positivity)

end YauGap.Endpoint
