module
public import R604.ActualGeneralMixedBranchCount

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_nat_polynomial_power_bound (p:ℕ[X])(D:ℕ):
    p.eval D≤(p.eval 1)*(D+1)^p.natDegree:=by
  rw [Polynomial.eval_eq_sum_range]
  calc
    _≤∑i∈Finset.range (p.natDegree+1),p.coeff i*(D+1)^p.natDegree:=by
      apply Finset.sum_le_sum
      intro i hi
      have hI:i≤p.natDegree:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ D) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hI))
    _=(p.eval 1)*(D+1)^p.natDegree:=by
      rw [←Finset.sum_mul,Polynomial.eval_eq_sum_range]
      simp

/-- Original D^{O(1)} L^a form, with constants depending exclusively on
fixed ambient dimension n, extracted from the genuine polynomial bound. -/
theorem actual_lemma_3_1_full (n:ℕ):
    ∃c:ℕ,∀{D a L:ℕ}{Y:Set (Ambient n)},
      SemialgebraicComplexity D Y → realDimensionLE Y a→∀Q:MvPolynomial (Fin n) ℝ,
      Q.totalDegree≤L→1≤L→
      Finite (actualTopologicalComponents {x∈Y|saEval Q x≠0})∧
      Nat.card (actualTopologicalComponents {x∈Y|saEval Q x≠0})≤c*(D+1)^c*L^a:=by
  let p:=actualBranchCoefficientPoly n
  let c:=max (p.eval 1) p.natDegree
  refine ⟨c,?_⟩
  intro D a L Y hY hA Q hQ hL
  have H:=actual_general_mixed_branch_count hY hA Q hQ hL
  have hC:p.eval D≤c*(D+1)^c:=
    (actual_nat_polynomial_power_bound p D).trans (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos D) (le_max_right _ _)))
  exact ⟨H.1,H.2.trans (Nat.mul_le_mul_right _ hC)⟩
end
end R604
