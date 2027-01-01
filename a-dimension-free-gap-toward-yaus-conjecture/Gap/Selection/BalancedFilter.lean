module

public import Gap.Selection.DefectForm
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Module

@[expose] public section

namespace YauGap.Selection

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The positive-endpoint polynomial used to center the finite normal
chain. The two natural exponents are the shifted endpoint powers. -/
noncomputable def normalChainBalanced (P R : H →ₗ[ℝ] H) (p a b : ℕ) (u : H) : H :=
  (4 : ℝ)^p • ((P : H → H)^[a] ((R : H → H)^[b] u))

/-- On the invariant linear core the normalized frequency
operator replaces one positive factor of the first resolvent by the
complementary factor. -/
theorem normal_chain_balanced_step (X P R : H →ₗ[ℝ] H)
    (hSplit : ∀ u, P u + R u = u) (hXP : ∀ u, X (P u) = R u)
    (p a b : ℕ) (u : H) :
    X (normalChainBalanced P R p (a+1) b u) = normalChainBalanced P R p a (b+1) u := by
  have hComm : Function.Commute (P : H → H) (R : H → H) :=
    resolvent_commute P R hSplit
  simp only [normalChainBalanced, map_smul, Function.iterate_succ_apply']
  rw [hXP, ← (hComm.iterate_left a) ((R : H → H)^[b] u)]

omit [NormedSpace ℝ H] in
private theorem normal_chain_iterate_norm (P : H → H) (hP : ∀ u, ‖P u‖ ≤ ‖u‖)
    (a : ℕ) (u : H) : ‖P^[a] u‖ ≤ ‖u‖ := by
  induction a with
  | zero => exact le_rfl
  | succ a ih => rw [Function.iterate_succ_apply']; exact (hP _).trans ih

/-- All shifted filters in the finite chain obey uniform norm and
defect bounds, directly from the individual contractions. -/
theorem normal_chain_balanced_bounds (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (P R : H →ₗ[ℝ] H) (hPn : ∀ u, ‖P u‖ ≤ ‖u‖) (hRn : ∀ u, ‖R u‖ ≤ ‖u‖)
    (hP : ∀ u, defect B (P u) ≤ defect B u) (hR : ∀ u, defect B (R u) ≤ defect B u)
    (p a b : ℕ) (u : H) :
    ‖normalChainBalanced P R p a b u‖ ≤ (4 : ℝ)^p * ‖u‖ ∧
      defect B (normalChainBalanced P R p a b u) ≤ (16 : ℝ)^p * defect B u := by
  have h4 : 0 ≤ (4 : ℝ)^p := by positivity
  constructor
  · rw [normalChainBalanced, norm_smul, Real.norm_of_nonneg h4]
    exact mul_le_mul_of_nonneg_left ((normal_chain_iterate_norm P hPn a _).trans
      (normal_chain_iterate_norm R hRn b u)) h4
  · have hC : ((4 : ℝ)^p)^2 = (16 : ℝ)^p := by rw [pow_right_comm]; norm_num
    rw [normalChainBalanced, defect_smul, hC]
    exact mul_le_mul_of_nonneg_left ((iterate_defect_contract B P hP a _).trans
      (iterate_defect_contract B R hR b u)) (by positivity : 0 ≤ (16 : ℝ)^p)

end YauGap.Selection
