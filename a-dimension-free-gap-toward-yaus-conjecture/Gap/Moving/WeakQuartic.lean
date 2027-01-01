module

public import Gap.Moving.WeakStressChain
public import Gap.Moving.CutoffQuartic
public import Gap.Moving.ObstaclePointwise
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem exists_abs_bound_of_compact_support {f : ℝ → ℝ}
    (hf : Continuous f) (hC : HasCompactSupport f) :
    ∃ M ≥ 0, ∀ x, |f x| ≤ M := by
  obtain ⟨C,hC'⟩ := hC.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · rw [← Real.norm_eq_abs]
    exact (hC' x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right _ _

theorem integral_bounded_multiplier_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} {φs : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hu : AEStronglyMeasurable u μ) (hφs : ∀ j, Continuous (φs j)) {M : ℝ}
    (hB : ∀ j x, |φs j x| ≤ M)
    (hlim : ∀ x, Tendsto (fun j => φs j x) atTop (𝓝 (φ x))) {k : X → ℝ}
    (hk : Integrable k μ) :
    Tendsto (fun j => ∫ x, φs j (u x) * k x ∂μ) atTop (𝓝 (∫ x, φ (u x) * k x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => M * ‖k x‖)
    (fun j => ((hφs j).comp_aestronglyMeasurable hu).mul hk.aestronglyMeasurable)
    (hk.norm.const_mul M)
  · intro j
    apply ae_of_all
    intro x
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (φs j (u x))]
    exact mul_le_mul_of_nonneg_right (hB j (u x)) (norm_nonneg _)
  · exact ae_of_all _ (fun x => (hlim (u x)).mul_const (k x))

/-- Weak chain rule for an arbitrary compactly supported C² outer
function on the original stress H² graph. -/
theorem weak_stress_chain_C2_outer (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (u : RoundDomain n) {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ) :
    (∫ x, φ (weightedH2Value p u x) * Lop A g x ∂weighted ρ) =
      (∫ x, deriv φ (weightedH2Value p u x) * weightedH2L p A h.2.1.continuous u x * g x ∂weighted ρ) -
      (∫ x, deriv (deriv φ) (weightedH2Value p u x) *
        ⟪A x (roundH2Gradient u x), roundH2Gradient u x⟫_ℝ * g x ∂weighted ρ) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let V := weightedH2Value p u
  let L := weightedH2L p A h.2.1.continuous u
  let D := weightedH2Gradient p u
  have hφd : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1+1) φ from hφ).deriv'
  obtain ⟨B₀, hb₀, hφ₀⟩ := exists_abs_bound_of_compact_support hφ.continuous hφC
  obtain ⟨B₁, hb₁, hφ₁⟩ := exists_abs_bound_of_compact_support hφd.continuous hφC.deriv
  obtain ⟨B₂, hb₂, hφ₂⟩ :=
    exists_abs_bound_of_compact_support hφd.continuous_deriv_one hφC.deriv.deriv
  let M := max B₀ (max B₁ B₂)
  have hM : 0 ≤ M := hb₀.trans (le_max_left _ _)
  obtain ⟨φs, hS, hsB, hsC⟩ := exists_smooth_scalar_twojet_approx hφC hφ
    (fun w => (hφ₀ w).trans (le_max_left _ _))
    (fun w => (hφ₁ w).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun w => (hφ₂ w).trans ((le_max_right _ _).trans (le_max_right B₀ (max B₁ B₂))))
  have hk₀ : Integrable (Lop A g) (weighted ρ) :=
    h.2.2.1.integrable (continuous_Lop h.2.1.continuous hg)
  obtain ⟨C,hC⟩ := norm_ae_bounded_round h.2.2.1.2.1 hg.continuous.continuousOn
  have hk₁ : Integrable (fun x => L x * g x) (weighted ρ) :=
    ((Lp.memLp L).integrable (by norm_num)).mul_bdd hg.continuous.aestronglyMeasurable hC
  let B := fun x => g x • A x
  have hB : Continuous B := hg.continuous.smul h.2.1.continuous
  obtain ⟨C₁,hC₁⟩ := norm_ae_bounded_round h.2.2.1.2.1 hB.continuousOn
  let BD := lpFiber B hB.aestronglyMeasurable C₁ hC₁ D
  have hk₂ : Integrable (fun x => ⟪A x (roundH2Gradient u x), roundH2Gradient u x⟫_ℝ * g x)
      (weighted ρ) := by
    apply (L2.integrable_inner (𝕜 := ℝ) BD D).congr
    filter_upwards [lpFiber_ae B hB.aestronglyMeasurable C₁ hC₁ D, weightedH2Gradient_ae p u]
      with x hx hdx
    change ⟪BD x,D x⟫_ℝ = _
    rw [show BD x = g x • A x (D x) from hx, real_inner_smul_left,
      show D x = roundH2Gradient u x from hdx, mul_comm]
  have hS₁ (j : ℕ) : Continuous (deriv (φs j)) := (hS j).continuous_deriv (by simp)
  have hS₂ (j : ℕ) : Continuous (deriv (deriv (φs j))) :=
    ((show ContDiff ℝ (∞+1) (φs j) by simpa using hS j).deriv').continuous_deriv (by simp)
  have hT₀ := integral_bounded_multiplier_tendsto (Lp.aestronglyMeasurable V)
    (fun j => (hS j).continuous) (fun j x => (hsB j x).1) (fun x => (hsC x).1) hk₀
  have hT₁ := integral_bounded_multiplier_tendsto (Lp.aestronglyMeasurable V)
    hS₁ (fun j x => (hsB j x).2.1) (fun x => (hsC x).2.1) hk₁
  have hT₂ := integral_bounded_multiplier_tendsto (Lp.aestronglyMeasurable V)
    hS₂ (fun j x => (hsB j x).2.2) (fun x => (hsC x).2.2) hk₂
  have he := tendsto_nhds_unique hT₀ ((hT₁.sub hT₂).congr fun j => by
    have hj := weak_stress_chain_smooth_outer hn p h u hg (hS j) hM
      (fun w => (hsB j w).1) (fun w => (hsB j w).2.1) (fun w => (hsB j w).2.2)
    simpa only [mul_assoc] using hj.symm)
  simpa only [mul_assoc] using he

/-- The exact weak second-order stress identity for the quartic obstacle
on its actual round graph, with the same bounded-above member. -/
theorem obstacleStressExpression_weakGreen (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (u : RoundDomain n) (b B : ℝ)
    (hu : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x < B)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ x, obstacleWeight b (weightedH2Value p u) x * Lop A g x ∂weighted ρ) =
      (∫ x, 4 * posPow 3 (weightedH2Value p u x-b) * weightedH2L p A h.2.1.continuous u x * g x
        ∂weighted ρ) -
      (∫ x, 12 * posPow 2 (weightedH2Value p u x-b) *
        ⟪A x (roundH2Gradient u x), roundH2Gradient u x⟫_ℝ * g x ∂weighted ρ) := by
  have hf := weak_stress_chain_C2_outer hn p h u hg (cappedQuartic_contDiff b B)
    (cappedQuartic_support b B)
  let V := weightedH2Value p u
  let L := weightedH2L p A h.2.1.continuous u
  let E := fun x => ⟪A x (roundH2Gradient u x), roundH2Gradient u x⟫_ℝ
  have h₀ : (∫ x, cappedQuartic b B (V x) * Lop A g x ∂weighted ρ) =
      ∫ x, obstacleWeight b V x * Lop A g x ∂weighted ρ :=
    integral_congr_ae (hu.mono fun x hx => by
      change cappedQuartic b B (V x) * Lop A g x = obstacleWeight b V x * Lop A g x
      rw [(cappedQuartic_jet_eq hx).1]
      rfl)
  have h₁ : (∫ x, deriv (cappedQuartic b B) (V x) * L x * g x ∂weighted ρ) =
      ∫ x, 4 * posPow 3 (V x-b) * L x * g x ∂weighted ρ :=
    integral_congr_ae (hu.mono fun x hx => by
      change deriv (cappedQuartic b B) (V x) * L x * g x = 4 * posPow 3 (V x-b) * L x * g x
      rw [(cappedQuartic_jet_eq hx).2.1])
  have h₂ : (∫ x, deriv (deriv (cappedQuartic b B)) (V x) * E x * g x ∂weighted ρ) =
      ∫ x, 12 * posPow 2 (V x-b) * E x * g x ∂weighted ρ :=
    integral_congr_ae (hu.mono fun x hx => by
      change deriv (deriv (cappedQuartic b B)) (V x) * E x * g x =
        12 * posPow 2 (V x-b) * E x * g x
      rw [(cappedQuartic_jet_eq hx).2.2])
  change (∫ x, cappedQuartic b B (V x) * Lop A g x ∂weighted ρ) =
    (∫ x, deriv (cappedQuartic b B) (V x) * L x * g x ∂weighted ρ) -
    (∫ x, deriv (deriv (cappedQuartic b B)) (V x) * E x * g x ∂weighted ρ) at hf
  rwa [h₀,h₁,h₂] at hf

end YauGap.Moving
