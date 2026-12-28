module
public import R533.ActualContactClearedSystem
public import R533.ActualContactClearNumeratorDegree
@[expose] public section
noncomputable section
namespace R533.Actual
open MvPolynomial ContactExpr Finset Set
open scoped BigOperators

variable {F K R U I:Type*} [Field F] [Field K]
    [Fintype R] [Fintype U] [Fintype I] [DecidableEq R] [DecidableEq U] [DecidableEq I]

def clearedContactDegreeBudget (I:Type*) [Fintype I]
    (E:ContactExpr F R (Option U)) (W:ℕ) : ℕ :=
    W*(clearBase E+2)+clearPos E+clearNeg E+Fintype.card I

/-- All equations of the actual equivalent denominator-cleared system have
weighted degree O(W) when the Laurent z-exponents are O(W) and the remaining
syntax degrees and contact count are uniformly bounded. -/
theorem clearedContactSystem_degree (η:F→+*K) (E:ContactExpr F R (Option U)) (W:ℕ)
    (p : ClearedContactPoly K R U I) (hp:p∈clearedContactSystem η E) :
    p.weightedTotalDegree (clearedContactWeight W) ≤ clearedContactDegreeBudget I E W := by
  let w := clearedContactWeight (R:=R) (U:=U) (I:=I) W
  let N := clearNeg E
  let M := clearedContactDegreeBudget I E W
  have hM : M=W*(clearBase E+2)+clearPos E+N+Fintype.card I := rfl
  rw [Nat.mul_add] at hM
  have hz (i:I) : (X (clearZVar i): ClearedContactPoly K R U I).weightedTotalDegree w≤1 :=
    affine_weighted_X_le (R:=K) w _
  have hLam (i:I) : (X (clearLamVar i): ClearedContactPoly K R U I).weightedTotalDegree w≤W :=
    affine_weighted_X_le (R:=K) w _
  have hconst : (1:ClearedContactPoly K R U I).weightedTotalDegree w≤M :=
    (affine_weighted_C_le w (1:K)).trans (Nat.zero_le _)
  have hT : (X clearTVar:ClearedContactPoly K R U I).weightedTotalDegree w≤W :=
    affine_weighted_X_le (R:=K) w _
  have hI : (X clearInvVar:ClearedContactPoly K R U I).weightedTotalDegree w≤W :=
    affine_weighted_X_le (R:=K) w _
  have hzpow (i:I) : (X (clearZVar i)^N: ClearedContactPoly K R U I).weightedTotalDegree w≤N :=
    (affine_weighted_pow_le w _ N).trans (by simpa using Nat.mul_le_mul_left N (hz i))
  have hnum (i:I) (G:ContactExpr F R (Option U))
      (hNeg:clearNeg G≤N) (hPos:clearPos G≤clearPos E) (hBase:clearBase G≤clearBase E) :
      (clearPaddedNumerator η i N G).weightedTotalDegree w ≤
        W*clearBase E+clearPos E+N := by
    exact (clearPaddedNumerator_degree η i W N G hNeg).trans
      (add_le_add (add_le_add (Nat.mul_le_mul_left W hBase) hPos) le_rfl)
  have hweightterm (i:I) (G:ContactExpr F R (Option U))
      (hNeg:clearNeg G≤N) (hPos:clearPos G≤clearPos E) (hBase:clearBase G≤clearBase E) :
      (X (clearLamVar i)*clearPaddedNumerator η i N G).weightedTotalDegree w ≤ M := by
    exact (affine_weighted_mul_le w _ _).trans
      ((add_le_add (hLam i) (hnum i G hNeg hPos hBase)).trans (by omega))
  change weightedTotalDegree w p≤M
  unfold clearedContactSystem at hp
  rcases hp with (((((hp|hp)|hp)|hp)|hp)|hp)
  · rcases hp with hp|hp
    · subst p
      unfold clearedInverseEquation
      apply affine_weighted_sub_le w _ _ M _ hconst
      have hProd : (∏i:I,X (clearZVar i):ClearedContactPoly K R U I).weightedTotalDegree w≤Fintype.card I := by
        apply (affine_weighted_prod_le w Finset.univ (fun i:I=>X (clearZVar i)) (fun _=>1)
          (fun i _=>hz i)).trans
        simp
      exact (affine_weighted_mul_le w _ _).trans ((add_le_add hI hProd).trans (by omega))
    · have he:p=clearedWeightEquation (clearNeg E):=hp
      subst p
      unfold clearedWeightEquation
      apply affine_weighted_sub_le w _ _ M _ hconst
      apply affine_weighted_sum_le w
      intro i _
      exact (affine_weighted_mul_le w _ _).trans
        ((add_le_add (hLam i) (hzpow i)).trans (by omega))
  · obtain ⟨u,rfl⟩:=hp
    unfold clearedUnitEquation
    apply affine_weighted_sub_le w _ _ M _ hconst
    have hU₁ : (X (clearUnitVar u):ClearedContactPoly K R U I).weightedTotalDegree w≤W :=
      affine_weighted_X_le (R:=K) w _
    have hU₂ : (X (clearUnitInvVar u):ClearedContactPoly K R U I).weightedTotalDegree w≤W :=
      affine_weighted_X_le (R:=K) w _
    exact (affine_weighted_mul_le w _ _).trans ((add_le_add hU₁ hU₂).trans (by omega))
  · obtain ⟨i,rfl⟩:=hp
    unfold clearedValueEquation
    apply affine_weighted_sub_le w _ _ M
    · exact (clearNumerator_degree η i W E).trans (by omega)
    · exact (affine_weighted_mul_le w _ _).trans ((add_le_add hT (hzpow i)).trans (by omega))
  · obtain ⟨i,rfl⟩:=hp
    exact (hnum i _ (clearNeg_euler none E) (clearPos_euler none E) (clearBase_euler none E)).trans (by omega)
  · obtain ⟨r,rfl⟩:=hp
    unfold clearedRealGradientEquation
    apply affine_weighted_sum_le w
    intro i _
    exact hweightterm i _ (clearNeg_partial r E) (clearPos_partial r E) (clearBase_partial r E)
  · obtain ⟨u,rfl⟩:=hp
    unfold clearedUnitGradientEquation
    apply affine_weighted_sum_le w
    intro i _
    exact hweightterm i _ (clearNeg_euler (some u) E) (clearPos_euler (some u) E) (clearBase_euler (some u) E)

end R533.Actual
