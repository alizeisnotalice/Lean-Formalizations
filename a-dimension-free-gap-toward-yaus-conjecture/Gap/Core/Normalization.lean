module

public import Gap.Core.Integrability
public import Gap.Core.Round
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Normalizing a single common test and selecting inputs in varying dimensions -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace YauGap

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

/-- Subtract the common mean once and normalize the resulting mass to one. -/
def normalizeTest (τ : Measure (Amb n)) (v : Amb n → ℝ) : Amb n → ℝ :=
  (Real.sqrt (variance τ v))⁻¹ • (fun x => v x - ∫ y, v y ∂τ)

theorem IsStress.normalizeTest_mean (h : IsStress τ A) {v : Amb n → ℝ} (hv : Continuous v) :
    ∫ x, normalizeTest τ v x ∂τ = 0 := by
  have : IsProbabilityMeasure τ := h.1
  simp only [normalizeTest, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_sub (h.integrable hv) (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self, mul_zero]

theorem normalizeTest_mass {v : Amb n → ℝ} (hp : 0 < variance τ v) :
    massSq τ (normalizeTest τ v) = 1 := by
  simp only [normalizeTest, massSq, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt hp.le, integral_const_mul]
  exact inv_mul_cancel₀ hp.ne'

theorem normalizeTest_smooth {v : Amb n → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (normalizeTest τ v) := by
  exact contDiff_const.smul (hv.sub contDiff_const)

theorem normalizeTest_energy (A : Amb n → End n) (v : Amb n → ℝ) :
    energy τ A (normalizeTest τ v) = (variance τ v)⁻¹ * energy τ A v := by
  have hg (x : Amb n) : gradient (normalizeTest τ v) x =
      (Real.sqrt (variance τ v))⁻¹ • gradient v x := by
    simp only [gradient, normalizeTest, fderiv_const_smul_field, Pi.smul_apply,
      fderiv_sub_const, map_smul]
  have he (x : Amb n) : ⟪A x (gradient (normalizeTest τ v) x),
        gradient (normalizeTest τ v) x⟫_ℝ =
      (variance τ v)⁻¹ * ⟪A x (gradient v x), gradient v x⟫_ℝ := by
    rw [hg, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (variance_nonneg _ _)]
  simp only [energy, he, integral_const_mul]

/-- All input dimensions are quantified inside the bound. -/
def RegularBound (c : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Amb n → ℝ) (A : Amb n → End n), SmoothPair ρ A →
    ∀ v : Amb n → ℝ, ContDiff ℝ ∞ v →
      (1/2 + c) * variance (weighted ρ) v ≤ energy (weighted ρ) A v

/-- A normalized test on one smooth positive stress. -/
structure Input where
  dim : ℕ
  dim_ge : 2 ≤ dim
  ρ : Amb dim → ℝ
  A : Amb dim → End dim
  pair : SmoothPair ρ A
  v : Amb dim → ℝ
  smooth : ContDiff ℝ ∞ v
  mean : (∫ x, v x ∂weighted ρ) = 0
  mass : massSq (weighted ρ) v = 1

namespace Input

def cost (u : Input) := energy (weighted u.ρ) u.A u.v

theorem variance_one (u : Input) : variance (weighted u.ρ) u.v = 1 := by
  rw [u.pair.2.2.1.variance_eq u.smooth.continuous, u.mean, u.mass]
  simp

theorem lower_bound (u : Input) {c : ℝ} (hc : RegularBound c) :
    1/2 + c ≤ u.cost := by
  have hi := hc u.dim u.dim_ge u.ρ u.A u.pair u.v u.smooth
  rw [u.variance_one, mul_one] at hi
  exact hi

end Input

theorem exists_input_below {c : ℝ} (hc : ¬ RegularBound c) :
    ∃ u : Input, u.cost < 1/2 + c := by
  unfold RegularBound at hc
  push Not at hc
  obtain ⟨n,hn,ρ,A,h,v,hv,he⟩ := hc
  have hs := h.2.2.1
  have hp : 0 < variance (weighted ρ) v := by
    refine lt_of_le_of_ne (variance_nonneg _ _) ?_
    intro h0
    rw [← h0, mul_zero] at he
    exact (hs.energy_nonneg _).not_gt he
  refine ⟨⟨n,hn,ρ,A,h,normalizeTest (weighted ρ) v, normalizeTest_smooth hv,
    hs.normalizeTest_mean hv.continuous, normalizeTest_mass hp⟩, ?_⟩
  change energy (weighted ρ) A (normalizeTest (weighted ρ) v) < _
  rw [normalizeTest_energy, inv_mul_lt_iff₀ hp, mul_comm]
  exact he

/-- A counterexample may change dimension at every index. No lower bound
is needed to get the strict upper estimates. -/
theorem regular_gap_iff_no_bad_sequence :
    (∃ c : ℝ, 0 < c ∧ RegularBound c) ↔
      ¬ ∃ u : ℕ → Input, ∀ i, (u i).cost < 1/2 + 1 / ((i : ℝ) + 1) := by
  constructor
  · rintro ⟨c,hc,h⟩ ⟨u,hu⟩
    obtain ⟨i,hi⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hc)).exists
    exact ((u i).lower_bound h).not_gt ((hu i).trans (add_lt_add_right hi _))
  · intro h
    by_contra! hn
    exact h (Classical.axiomOfChoice
      (fun i : ℕ => exists_input_below (hn (1 / ((i:ℝ) + 1)) (by positivity))))

/-- After the half bound, the preceding obstruction is precisely approach
to the endpoint by unit centered tests. -/
theorem regular_gap_iff_no_endpoint (half : RegularBound 0) :
    (∃ c : ℝ, 0 < c ∧ RegularBound c) ↔
      ¬ ∃ u : ℕ → Input, Tendsto (fun i => (u i).cost) atTop (𝓝 (1/2)) := by
  constructor
  · rintro ⟨c,hc,h⟩ ⟨u,hu⟩
    have hm := ge_of_tendsto' hu (fun i => (u i).lower_bound h)
    linarith
  · intro h
    rw [regular_gap_iff_no_bad_sequence]
    rintro ⟨u,hu⟩
    apply h
    refine ⟨u, ?_⟩
    have ht : Tendsto (fun i : ℕ => (1/2:ℝ) + 1 / ((i:ℝ) + 1)) atTop (𝓝 (1/2)) := by
      simpa using (tendsto_const_nhds (x := (1/2:ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => by simpa using (u i).lower_bound half) (fun i => (hu i).le)

end YauGap
