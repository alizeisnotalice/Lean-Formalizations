module

public import Gap.Endpoint.MarkerCutoffMultiplier
public import Gap.Endpoint.TangentMultiplier
public import Gap.Endpoint.DefectCutoffExterior

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Moving Geometry Selection
open scoped ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ}

/-- The exceptional heat gradient is a genuine smooth tangential test;
a signed fixed-order resolvent has the same (P:20) multiplier bound
as a nonnegative one when its value and scaled Laplacian are bounded. -/
theorem defect_fixed_gradient_trace {a : ℝ} (ha : 0 < a)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχC : HasCompactSupport χ)
    (hχB : ∀ y, χ y ∈ Icc 0 1) (hχ₀ : ∀ y ≤ a, χ y=0) :
    ∃ C ≥ 0, ∀ {n : ℕ} (_hn : 0 < n) {ρ p : Amb n → ℝ} (_hρ : Continuous ρ)
      {s t M D Hmass Hgrad : ℝ} (_hs : 0 < s) (_ht : 0 < t) (_ht₁ : t ≤ 1)
      (_hM : 0 ≤ M) (_hD : 0 ≤ D) (_hMass : 0 ≤ Hmass) (_hGrad : 0 ≤ Hgrad)
      (_hρ₀ : ∀ᵐ y ∂round n, 0 ≤ ρ y) (_hp : ContDiff ℝ ∞ p) (F J : RoundDomain n)
      (_hFB : ∀ᵐ y ∂round n, roundH2Value F y ∈ Icc 0 1)
      (_hJB : ∀ᵐ y ∂round n, |roundH2Value J y| ≤ M)
      (_hL : ∀ᵐ y ∂round n, |roundH2D n J y| ≤ D*ρ y/s)
      (_hFmass : ∀ᵐ x ∂round n,
        positiveHeatPrimitive n t (fun y => ρ y*(roundH2Value F y)^2/s) x ≤ ENNReal.ofReal Hmass)
      (_hFgrad : ∀ᵐ x ∂round n,
        positiveHeatPrimitive n t (fun y => ‖roundH2Gradient F y‖^2) x ≤ ENNReal.ofReal Hgrad),
      (∫ x, (weakProfile F χ x)^2*‖roundH2Gradient J x‖^2*‖gradS p x‖^2 ∂round n) ≤
        3*(2*M*D*(((a^2)⁻¹*Hmass)/(1-Real.exp (-1)))+
          8*M^2*((C^2*Hgrad)/(1-Real.exp (-1))+1)) * roundFieldCost n t (gradS p) := by
  obtain ⟨C,hC,hScalar⟩ := second_marker_cutoff_multiplier ha hχ hχC hχB hχ₀
  refine ⟨C,hC,?_⟩
  intro n hn ρ p hρ s t M D Hmass Hgrad hs ht ht₁ hM hD hMass hGrad hρ₀ hp F J hFB hJB hL hFmass hFgrad
  let R := 2*M*D*(((a^2)⁻¹*Hmass)/(1-Real.exp (-1)))+8*M^2*((C^2*Hgrad)/(1-Real.exp (-1))+1)
  have hβ : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hR : 0 ≤ R := by unfold R; positivity
  let E x := (weakProfile F χ x)^2*‖roundH2Gradient J x‖^2
  have hE : Integrable E (round n) := by
    have he : AEStronglyMeasurable (weakProfile F χ) (round n) :=
      hχ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    refine ((Lp.memLp (roundH2Gradient J)).integrable_norm_pow (p := 2) (by norm_num)).bdd_mul
      (he.pow 2) (c := 1) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hχB _).1 (hχB _).2
  exact round_integrable_multiplier_to_tangent hn ht ht₁ hR hE
    (fun q hq => hScalar hn hρ hs ht hM hD hMass hGrad hρ₀ hq F J hFB hJB hL hFmass hFgrad)
    (contDiff_gradS hp) (fun x hx => proj_tangent hn hx _)

/-- The intrinsic derivative of the exceptional heat cutoff is paid
by the physical weighted heat primitive of the thresholded marker,
at cost proportional to the original scale s. -/
theorem defect_marker_stress_trace (hn : 0 < n)
    {ρ p : Amb n → ℝ} {A : Amb n → End n} (pair : SmoothPair ρ A) (hp : ContDiff ℝ ∞ p)
    {a s t B : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) (ht₁ : t ≤ 1) (hB : 0 ≤ B)
    (F : RoundDomain n) (hF : ∀ᵐ y ∂round n, roundH2Value F y ∈ Icc 0 1)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχB : ∀ y, χ y ∈ Icc 0 1) (hχ₀ : ∀ y ≤ a, χ y=0)
    (hHeat : ∀ᵐ x ∂round n,
      positiveHeatPrimitive n t (fun y => ρ y*(roundH2Value F y)^2/s) x ≤ ENNReal.ofReal B) :
    (∫ x, (weakProfile F χ x)^2*‖gradS p x‖^2 ∂weighted ρ) ≤
      (3*(a^2)⁻¹*B/(1-Real.exp (-1))) * (s*roundFieldCost n t (gradS p)) := by
  let vol := round n
  let w := roundH2Value F
  let U x := ρ x*(w x)^2/s
  have hρ₀ : ∀ᵐ x ∂vol, 0 ≤ ρ x := (round_support n).mono fun x hx => (pair.2.2.2 x hx).1.le
  have hρi : Integrable ρ vol := (memLp_roundSupport (round_support n) pair.1.continuous).integrable (by norm_num)
  have hU : Integrable U vol := by
    apply (hρi.mul_bdd ((Lp.aestronglyMeasurable w).pow 2) (c := 1) ?_).div_const s
    filter_upwards [hF] with x hx
    change ‖(w x)^2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hx.1 hx.2
  have hU₀ : ∀ᵐ x ∂vol, 0 ≤ U x := hρ₀.mono fun x hx => div_nonneg (mul_nonneg hx (sq_nonneg _)) hs.le
  have hβ : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hTrace := round_integrable_multiplier_to_tangent hn ht ht₁ (div_nonneg hB hβ.le) hU
    (fun _ hq => round_positive_trace_integrable hn hU hU₀ hq ht hB hHeat)
    (contDiff_gradS hp) (fun x hx => proj_tangent hn hx _)
  have yi (f : ℝ → ℝ) (hf : Continuous f) (hfb : ∀ y, f y ∈ Icc 0 1) :
      Integrable (fun x => ρ x*(f (w x))^2) vol := by
    refine hρi.mul_bdd ((hf.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)).pow 2)
      (c := 1) (Eventually.of_forall fun x => ?_)
    change ‖(f (w x))^2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hfb _).1 (hfb _).2
  obtain ⟨M,hM⟩ := norm_ae_bounded_round (round_support n)
    ((contDiff_gradS hp).continuous.norm.pow 2).continuousOn
  let P x := ‖gradS p x‖^2
  have hi : Integrable (fun x => (ρ x*(χ (w x))^2)*P x) vol :=
    (yi χ hχ hχB).mul_bdd ((contDiff_gradS hp).continuous.norm.pow 2).aestronglyMeasurable hM
  have hi' : Integrable (fun x => U x*P x) vol :=
    hU.mul_bdd ((contDiff_gradS hp).continuous.norm.pow 2).aestronglyMeasurable hM
  have hc : 0 ≤ s*(a^2)⁻¹ := mul_nonneg hs.le (inv_nonneg.mpr (sq_nonneg _))
  calc
    _ = ∫ x,(ρ x*(χ (w x))^2)*P x ∂vol := by
      rw [weighted_integral_eq_mul pair]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        change ρ x*((χ (w x))^2*P x) = _
        ring)
    _ ≤ s*(a^2)⁻¹*(∫ x,U x*P x ∂vol) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hi (hi'.const_mul _) ?_
      filter_upwards [hρ₀] with x hx
      have hC : (χ (w x))^2 ≤ (a^2)⁻¹*(w x)^2 := by
        by_cases hZero : χ (w x)=0
        · simp only [hZero,zero_pow (by norm_num : 2 ≠ 0)]
          positivity
        · have hw : a ≤ w x := le_of_lt (lt_of_not_ge (fun hw => hZero (hχ₀ _ hw)))
          have h₁ : (a^2)⁻¹*(a^2) ≤ (a^2)⁻¹*(w x)^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hw 2) (by positivity)
          rw [inv_mul_cancel₀ (pow_ne_zero _ ha.ne')] at h₁
          exact (pow_le_one₀ (hχB _).1 (hχB _).2).trans h₁
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hx) (sq_nonneg _)).trans_eq
        (by change _ = s*(a^2)⁻¹*(ρ x*(w x)^2/s*P x); field_simp [hs.ne']; rfl)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hTrace hc).trans_eq (by ring)

end YauGap.Endpoint
