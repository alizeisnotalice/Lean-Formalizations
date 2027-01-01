module

public import Gap.Moving.RoundInverse
public import Gap.Moving.Continuation

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

variable {n : ℕ} {μ : Measure (Amb n)}

/-- Genuine multiplication by a continuous scalar coefficient in (L^2) on
the physical sphere. -/
def roundMul (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    (p : Amb n → ℝ) (hp : Continuous p) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let F : Amb n → (ℝ →L[ℝ] ℝ) := fun x => p x • ContinuousLinearMap.id ℝ ℝ
  have hF : Continuous F := hp.smul continuous_const
  let hbound := norm_ae_bounded_round (F := ℝ →L[ℝ] ℝ) hμ hF.continuousOn
  exact lpFiber F hF.aestronglyMeasurable hbound.choose hbound.choose_spec

theorem roundMul_ae (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {p : Amb n → ℝ} (hp : Continuous p) (u : Lp ℝ 2 μ) :
    roundMul hμ p hp u =ᵐ[μ] fun x => p x * u x := by
  let F : Amb n → (ℝ →L[ℝ] ℝ) := fun x => p x • ContinuousLinearMap.id ℝ ℝ
  have hF : Continuous F := hp.smul continuous_const
  let hbound := norm_ae_bounded_round (F := ℝ →L[ℝ] ℝ) hμ hF.continuousOn
  exact lpFiber_ae F hF.aestronglyMeasurable hbound.choose hbound.choose_spec u

theorem roundMul_nonneg_pair (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {p : Amb n → ℝ} (hp : Continuous p) (hpos : ∀ᵐ x ∂μ, 0 ≤ p x) (u : Lp ℝ 2 μ) :
    0 ≤ ⟪u, roundMul hμ p hp u⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [roundMul_ae hμ hp u, hpos] with x hx hpₓ
  rw [hx]
  change 0 ≤ (p x * u x) * u x
  rw [mul_assoc, ← pow_two]
  positivity

/-- Shifted volume Laplacian with positive continuous potential. -/
def roundPotentialLoad (b : ℝ) (p : Amb n → ℝ) (hp : Continuous p) :
    RoundDomain n →L[ℝ] Lp ℝ 2 (round n) :=
  (roundMul (round_support n) p hp).comp roundH2Value + b • roundH2D n

set_option maxHeartbeats 400000 in
/-- The positive potential does not require a separate elliptic regularity
assumption: uniform graph estimates permit continuation from a positive
constant potential. -/
theorem bijective_roundPotentialLoad (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {p : Amb n → ℝ} (hp : Continuous p) (hpos : ∀ x, ‖x‖ = Real.sqrt n → 0 < p x) :
    Function.Bijective (roundPotentialLoad b p hp) := by
  have hSphere : (sphere (0 : Amb n) (Real.sqrt n)).Nonempty := by
    let e := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
    refine ⟨Real.sqrt n • e 0, ?_⟩
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), e.orthonormal.norm_eq_one, mul_one]
  obtain ⟨x₀, hx₀, ha₀⟩ :=
    (isCompact_sphere (0 : Amb n) _).exists_isMinOn hSphere hp.continuousOn
  let a := p x₀
  have ha : 0 < a := hpos x₀ (by simpa using hx₀)
  let M := roundMul (round_support n) (fun x => p x - a) (hp.sub continuous_const)
  let T := shiftedRoundLoad (n := n) a b
  let B := M.comp (roundH2Value (τ := round n) (hτ := round_support n))
  have hB (u : Lp ℝ 2 (round n)) : 0 ≤ ⟪u, M u⟫_ℝ := by
    apply roundMul_nonneg_pair
    filter_upwards [round_support n] with x hx
    exact sub_nonneg.mpr (ha₀ (by simpa using hx))
  have hcont : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : RoundDomain n,
      ‖u‖ ≤ max a⁻¹ ((1 + (a + ‖M‖) * a⁻¹) / b) * ‖(T + t • B) u‖ := by
    intro t ht u
    let v := roundH2Value u
    let w := roundH2D n u
    let y := (T + t • B) u
    have hy : y = a • v + b • w + t • M v := rfl
    have hvy : a * ‖v‖^2 ≤ ‖v‖ * ‖y‖ := by
      have hinner : a * ‖v‖^2 ≤ ⟪v, y⟫_ℝ := by
        rw [hy, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hD : 0 ≤ ⟪v, w⟫_ℝ := roundH2D_pair_nonneg hn u
        have h₁ := mul_nonneg hb.le hD
        have h₂ := mul_nonneg ht.1 (hB v)
        linarith
      exact hinner.trans (real_inner_le_norm _ _)
    have hv : ‖v‖ ≤ a⁻¹ * ‖y‖ := by
      by_cases hzero : ‖v‖ = 0
      · rw [hzero]; positivity
      have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hzero)
      have h := (le_div_iff₀ ha).mpr
        ((le_of_mul_le_mul_left (show ‖v‖ * (‖v‖ * a) ≤ ‖v‖ * ‖y‖ by
          convert hvy using 1 <;> ring) hvpos))
      simpa [div_eq_inv_mul] using h
    have hw : ‖w‖ ≤ ((1 + (a + ‖M‖) * a⁻¹) / b) * ‖y‖ := by
      have hWy : b • w = y - (a • v + t • M v) := by rw [hy]; abel
      have hterm : ‖a • v + t • M v‖ ≤ (a + ‖M‖) * ‖v‖ := by
        calc
          _ ≤ ‖a • v‖ + ‖t • M v‖ := norm_add_le _ _
          _ ≤ (a + ‖M‖) * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos ha, abs_of_nonneg ht.1, add_mul]
            apply add_le_add_right _ _
            exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (M.le_opNorm v)
      have hWy' : b * ‖w‖ ≤ ‖y‖ + (a + ‖M‖) * ‖v‖ := by
        rw [← abs_of_pos hb, ← Real.norm_eq_abs, ← norm_smul, hWy]
        exact (norm_sub_le _ _).trans (add_le_add_right hterm _)
      have hV' := mul_le_mul_of_nonneg_left hv (add_nonneg ha.le (norm_nonneg M))
      have hwdiv := (le_div_iff₀ hb).mpr (show ‖w‖ * b ≤ _ by simpa [mul_comm] using hWy')
      apply (le_of_le_of_eq (hwdiv.trans (div_le_div_of_nonneg_right (add_le_add_right hV' _) hb.le)))
      ring
    have hjet := physical_jet_components_le hn u
    change max ‖v‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖) ≤ _
    rw [max_le_iff, max_le_iff]
    exact ⟨hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      hjet.1.trans (hw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))),
      hjet.2.trans (hw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))⟩
  have hbij := bijective_affine_of_uniform_lower_bound T B
    (show 0 ≤ max a⁻¹ ((1 + (a + ‖M‖) * a⁻¹) / b) from (inv_nonneg.mpr ha.le).trans (le_max_left _ _))
    (bijective_shiftedRoundLoad hn ha hb) hcont
  have he : T + B = roundPotentialLoad b p hp := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    let v := roundH2Value u
    let w := roundH2D n u
    change (a • v + b • w + M v : Lp ℝ 2 (round n)) =ᵐ[round n]
      (roundMul (round_support n) p hp v + b • w : Lp ℝ 2 (round n))
    filter_upwards [Lp.coeFn_add (a • v + b • w) (M v), Lp.coeFn_add (a • v) (b • w),
      Lp.coeFn_smul a v, Lp.coeFn_smul b w, Lp.coeFn_add (roundMul (round_support n) p hp v) (b • w),
      roundMul_ae (round_support n) hp v,
      roundMul_ae (round_support n) (hp.sub continuous_const) v]
      with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₃, h₅, h₄, h₆, show (M v) x = (p x - a) * v x from h₇]
    ring
  rwa [he] at hbij

end YauGap.Moving
