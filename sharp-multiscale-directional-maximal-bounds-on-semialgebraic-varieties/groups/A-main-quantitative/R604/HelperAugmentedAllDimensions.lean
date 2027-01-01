module
public import R604.HelperAugmentedPreparationReceiver
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- Uniform original augmented multiplier estimate in every intrinsic dimension,
using the actual unconditional polynomial semialgebraic preparation. -/
theorem actual_augmented_all_dimensions (k:ℕ):∀a n s q:ℕ,∃L P0:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧
    AugmentedGroupSquareClass a n s q k L P0 p C:=by
  induction k using Nat.strong_induction_on with
  | ind k ih=>
    intro a n s q
    by_cases h0:k=0
    · subst k
      exact actual_augmented_group_zero_class a n s q
    by_cases h1:k=1
    · subst k
      exact actual_augmented_group_one_class a n s q
    have hk:2≤k:=by omega
    let m:=k-1
    have hm:1≤m:=by dsimp [m];omega
    have hkM:k=m+1:=by dsimp [m];omega
    have hmK:m<k:=by omega
    apply actual_augmented_group_chart_bound_receiver
    intro j hj
    by_cases hjK:j<k
    · exact ih j hjK j n s q
    have hjEq:j=k:=le_antisymm hj (le_of_not_gt hjK)
    subst j
    obtain ⟨LL,PL,pL,CL,hCL,hL⟩:=ih m hmK (m+1) n s q
    obtain ⟨LI,PI,pI,CI,hCI,hI⟩:=ih m hmK m n (s*(n+1)) q
    have hPrep:GroupPreparationAvailable m n (s+q) (paramJointTreeWeightPoly m (n+1) (s+q)) (paramFinalPieceCountPoly m (n+1) (s+q)) (paramFinalPieceDegreePoly m (n+1) (s+q)):=actual_group_preparation_polynomial m n (s+q)
    obtain ⟨L,P0,p,C,hC,H⟩:=actual_augmented_group_preparation_receiver m n s q LL PL LI PI hm _ _ _ pL pI CL CI hCL hCI hPrep hL hI
    have HH:AugmentedGroupSquareClass k n s q k L P0 p C:=
      @Eq.mp (AugmentedGroupSquareClass (m+1) n s q (m+1) L P0 p C) (AugmentedGroupSquareClass k n s q k L P0 p C)
        (congrArg (fun l=>AugmentedGroupSquareClass l n s q l L P0 p C) hkM.symm) H
    exact ⟨L,P0,p,C,hC,HH⟩

end
end R604
