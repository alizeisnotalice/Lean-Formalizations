module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic

@[expose] public section

namespace YauGap.Moving

open Function
open scoped NNReal

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Stability of bijectivity under a perturbation smaller than the inverse
bound at a fixed operator. -/
theorem bijective_of_small_perturbation {T B : V →L[ℝ] H} {C : ℝ}
    (hT : Bijective T) (hC : 0 ≤ C) (hbound : ∀ u, ‖u‖ ≤ C * ‖T u‖)
    (hsmall : C * ‖B‖ < 1) : Bijective (T + B) := by
  let e := LinearEquiv.ofBijective T.toLinearMap hT
  let k : ℝ≥0 := ⟨C * ‖B‖, mul_nonneg hC (norm_nonneg _)⟩
  let F (y : H) (u : V) := e.symm (y - B u)
  have hF (y : H) : ContractingWith k (F y) := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : T (F y u - F y v) = B (v - u) := by
      rw [map_sub]
      change e (e.symm (y - B u)) - e (e.symm (y - B v)) = _
      simp only [LinearEquiv.apply_symm_apply, map_sub]
      abel
    calc
      ‖F y u - F y v‖ ≤ C * ‖T (F y u - F y v)‖ := hbound _
      _ = C * ‖B (v - u)‖ := by rw [hdiff]
      _ ≤ C * (‖B‖ * ‖v - u‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) hC
      _ = (k : ℝ) * ‖u - v‖ := by rw [norm_sub_rev v u]; exact (mul_assoc _ _ _).symm
  have hfix (y : H) (u : V) : IsFixedPt (F y) u ↔ (T + B) u = y := by
    change e.symm (y - B u) = u ↔ T u + B u = y
    rw [LinearEquiv.symm_apply_eq]
    change y - B u = T u ↔ _
    constructor
    · intro heq
      rw [← heq, sub_add_cancel]
    · intro heq
      rw [← heq, add_sub_cancel_right]
  constructor
  · intro u v huv
    let y := (T + B) u
    exact (hF y).fixedPoint_unique' ((hfix y u).mpr rfl) ((hfix y v).mpr huv.symm)
  · intro y
    exact ⟨(hF y).fixedPoint (F y), (hfix y _).mp (hF y).fixedPoint_isFixedPt⟩

/-- An affine segment of bounded maps is invertible at the other endpoint if
it starts invertible and the segment has one lower bound in the domain norm. -/
theorem bijective_affine_of_uniform_lower_bound
    (T B : V →L[ℝ] H) {C : ℝ} (hC : 0 ≤ C) (hT : Bijective T)
    (hbound : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ u, ‖u‖ ≤ C * ‖(T + r • B) u‖) :
    Bijective (T + B) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C * ‖B‖))
  have hNpos : 0 < (N : ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hN)
  have hNne := ne_of_gt hNpos
  have hsmall : C * ‖(N : ℝ)⁻¹ • B‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    rw [← mul_left_comm, ← div_eq_inv_mul]
    rw [div_lt_iff₀ hNpos, one_mul]
    exact (le_max_right _ _).trans_lt hN
  have hstep (j : ℕ) (hj : j ≤ N) : Bijective (T + ((j : ℝ) / (N : ℝ)) • B) := by
    induction j with
    | zero => simpa using hT
    | succ j ih =>
      have hj₀ : j ≤ N := le_trans (Nat.le_succ _) hj
      have hr : (j : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_one hNpos).mpr (by exact_mod_cast hj₀)⟩
      have hb := bijective_of_small_perturbation (ih hj₀) hC (hbound _ hr) hsmall
      have heq : T + ((j : ℝ) / (N : ℝ)) • B + (N : ℝ)⁻¹ • B =
          T + ((j.succ : ℝ) / (N : ℝ)) • B := by
        rw [add_assoc, ← add_smul, Nat.cast_succ, add_div, one_div]
      rwa [heq] at hb
  simpa [div_self hNne] using hstep N le_rfl

open scoped InnerProductSpace

/-- A nonnegative cross pairing controls the domain norm along the entire
affine path, using just the lower bound at its starting point. -/
theorem bijective_add_of_nonnegative_cross
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (T B : V →L[ℝ] G) {C : ℝ} (hC : 0 ≤ C) (hT : Bijective T)
    (hbound : ∀ u, ‖u‖ ≤ C * ‖T u‖) (hcross : ∀ u, 0 ≤ ⟪T u, B u⟫_ℝ) :
    Bijective (T + B) := by
  apply bijective_affine_of_uniform_lower_bound T B hC hT
  intro r hr u
  apply (hbound u).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖T u‖ ^ 2 ≤ ‖T u + r • B u‖ ^ 2
  rw [norm_add_sq_real, real_inner_smul_right]
  linarith only [mul_nonneg hr.1 (hcross u), sq_nonneg ‖r • B u‖]

end YauGap.Moving
