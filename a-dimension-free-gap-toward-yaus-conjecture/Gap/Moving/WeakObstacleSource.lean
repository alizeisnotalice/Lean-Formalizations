module

public import Gap.Moving.WeakQuartic

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem roundGraph_stressEnergy_integrable (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) :
    Integrable (fun x => ⟪A x (roundH2Gradient u x), roundH2Gradient u x⟫_ℝ) (weighted ρ) := by
  let D := weightedH2Gradient p u
  obtain ⟨C,hC⟩ := norm_ae_bounded_round h.2.2.1.2.1 h.2.1.continuous.continuousOn
  let T := lpFiber A h.2.1.continuous.aestronglyMeasurable C hC D
  apply (L2.integrable_inner (𝕜 := ℝ) T D).congr
  filter_upwards [lpFiber_ae A h.2.1.continuous.aestronglyMeasurable C hC D,
    weightedH2Gradient_ae p u] with x hx hDx
  change ⟪T x,D x⟫_ℝ = _
  rw [show T x = A x (D x) from hx, show D x = roundH2Gradient u x from hDx]

theorem obstacle_posPow_integrable_mul (p : RoundDensityBounds ρ) (u : RoundDomain n)
    (b B : ℝ) (hu : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ B)
    (k : ℕ) (c : ℝ) {v : Amb n → ℝ} (hv : Integrable v (weighted ρ)) :
    Integrable (fun x => (c * posPow k (weightedH2Value p u x-b)) * v x) (weighted ρ) := by
  apply hv.bdd_mul (c := |c| * posPow k (B-b))
      (((continuous_posPow k).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (weightedH2Value p u)).sub aestronglyMeasurable_const)).const_mul c)
  filter_upwards [hu] with x hx
  change ‖c * posPow k (weightedH2Value p u x-b)‖ ≤ _
  unfold posPow
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (le_max_right (weightedH2Value p u x-b) 0) k)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right hx _) le_rfl) _

theorem obstacleWeight_integrable (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (b B : ℝ) (hu : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ B) :
    Integrable (obstacleWeight b (weightedH2Value p u)) (weighted ρ) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  change Integrable (fun x => posPow 4 (weightedH2Value p u x-b)) (weighted ρ)
  simpa only [one_mul, mul_one] using
    obstacle_posPow_integrable_mul p u b B hu 4 1 (integrable_const (1 : ℝ))

theorem obstacleStressExpression_integrable (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (b B : ℝ) (hu : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ B) :
    Integrable (obstacleStressExpression b p h u) (weighted ρ) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have he := roundGraph_stressEnergy_integrable p h u
  have hl := (Lp.memLp (weightedH2L p A h.2.1.continuous u)).integrable (by norm_num)
  exact (obstacle_posPow_integrable_mul p u b B hu 3 4 hl).sub
    (obstacle_posPow_integrable_mul p u b B hu 2 12 he)

/-- The obstacle stress expression is the actual weak L¹ stress
Laplacian, tested against any smooth ambient function. -/
theorem obstacleStressExpression_test (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (u : RoundDomain n) (b B : ℝ)
    (hu : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ B)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ x, obstacleWeight b (weightedH2Value p u) x * Lop A g x ∂weighted ρ) =
      ∫ x, obstacleStressExpression b p h u x * g x ∂weighted ρ := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hstrict := hu.mono fun x hx => hx.trans_lt (lt_add_one B)
  have he := obstacleStressExpression_weakGreen hn p h u b (B+1) hstrict hg
  obtain ⟨C,hC⟩ := norm_ae_bounded_round h.2.2.1.2.1 hg.continuous.continuousOn
  have hL := (Lp.memLp (weightedH2L p A h.2.1.continuous u)).integrable (by norm_num)
  have hA := roundGraph_stressEnergy_integrable p h u
  have hI₁ := (obstacle_posPow_integrable_mul p u b B hu 3 4 hL).mul_bdd
    hg.continuous.aestronglyMeasurable hC
  have hI₂ := (obstacle_posPow_integrable_mul p u b B hu 2 12 hA).mul_bdd
    hg.continuous.aestronglyMeasurable hC
  have hs := integral_sub hI₁ hI₂
  have hs' : (∫ x, obstacleStressExpression b p h u x * g x ∂weighted ρ) =
    (∫ x, 4 * posPow 3 (weightedH2Value p u x-b) * weightedH2L p A h.2.1.continuous u x * g x
      ∂weighted ρ) -
    (∫ x, 12 * posPow 2 (weightedH2Value p u x-b) *
      ⟪A x (roundH2Gradient u x), roundH2Gradient u x⟫_ℝ * g x ∂weighted ρ) := by
    simpa only [obstacleStressExpression, posPow, sub_mul] using hs
  exact he.trans hs'.symm

theorem obstacleStressExpression_integral_zero (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (u : RoundDomain n) (b B : ℝ)
    (hu : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ B) :
    (∫ x, obstacleStressExpression b p h u x ∂weighted ρ) = 0 := by
  have he := obstacleStressExpression_test hn p h u b B hu
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Amb n => (1 : ℝ)))
  have hd : gradS (fun _ : Amb n => (1 : ℝ)) = fun _ => 0 := by
    funext y
    simp [gradS, gradient, fderiv_const_apply]
  have hzero (x : Amb n) : Lop A (fun _ : Amb n => (1 : ℝ)) x = 0 := by
    simp [Lop, hessS, hd, covD, fderiv_const_apply]
  simpa only [hzero, mul_zero, integral_zero, mul_one] using he.symm

end YauGap.Moving
