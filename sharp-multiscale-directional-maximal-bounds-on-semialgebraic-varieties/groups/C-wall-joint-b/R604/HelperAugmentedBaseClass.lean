module
public import R604.HelperAugmentedChartBoundClass
public import R604.HelperAugmentedGeneralCurveClass
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_augmented_group_zero_local (n s q:ℕ):
    ∃L P:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧AugmentedGroupSquareClass 0 n s q 0 L P p C:=by
  obtain ⟨L,B,hB,H⟩:=actual_unitPsi_kernel_class s
  let C:ℝ≥0∞:=(ENNReal.ofReal B)^2*24^s
  refine ⟨L,2,1,C,by unfold C;finiteness,?_⟩
  intro Ψ M hM hΨ hMD D S V hV E hE f
  have hCard:E.card≤1:=by simpa using Finset.card_le_univ E
  have hKernel:=H Ψ M hM hΨ hMD
  apply (actual_augmentedPsi_finite_square Ψ E (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) f).trans
  have h1:ENNReal.ofReal (B*(M+1))=ENNReal.ofReal B*ENNReal.ofReal (M+1):=ENNReal.ofReal_mul hB.le
  rw [h1] at hKernel
  apply (mul_le_mul' (mul_le_mul' (mul_le_mul' (show (E.card:ℝ≥0∞)≤1 by exact_mod_cast hCard) (pow_le_pow_left' hKernel 2)) le_rfl) le_rfl).trans_eq
  simp [groupScaleSquared,C,mul_pow]
  ring

theorem actual_augmented_group_one_local (n s q:ℕ):
    ∃L P:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧AugmentedGroupSquareClass 1 n s q 1 L P p C:=by
  obtain ⟨L,P,C,hC,H⟩:=actual_one_parameter_augmented_log_bound_class n s q
  refine ⟨L,P,curveGroupCoverBudgetPoly (n+1) (s+q),C,hC,?_⟩
  intro Ψ M hM hΨ hMD D S V hV E hE f
  simpa [groupScaleSquared] using H Ψ M hM hΨ hMD hV E id hE f

theorem actual_augmented_group_zero_class (a n s q:ℕ):
    ∃L P:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧AugmentedGroupSquareClass a n s q 0 L P p C:=by
  apply actual_augmented_group_chart_bound_receiver
  intro j hj
  have hj0:j=0:=Nat.eq_zero_of_le_zero hj
  subst j
  exact actual_augmented_group_zero_local n s q

theorem actual_augmented_group_one_class (a n s q:ℕ):
    ∃L P:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧AugmentedGroupSquareClass a n s q 1 L P p C:=by
  apply actual_augmented_group_chart_bound_receiver
  intro j hj
  have h:j=0∨j=1:=by omega
  rcases h with rfl|rfl
  · exact actual_augmented_group_zero_local n s q
  · exact actual_augmented_group_one_local n s q

end
end R604
