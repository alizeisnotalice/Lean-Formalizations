module
public import R604.ActualPhysicalOrderedMarkerFormula
public import R604.ActualMarkerPairPredicate

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2000000

def physicalInfBudgetPoly (m:ℕ)(D:ℕ[X]):ℕ[X]:=
  (cadQEBudgetPoly (m+3)).comp (2*(cadQEBudgetPoly (m+2)).comp (D+4)+13)+1

theorem physicalInfBudgetPoly_eval (m:ℕ)(D:ℕ[X])(E:ℕ):
    (physicalInfBudgetPoly m D).eval E=cadQEBudget (m+3) (cadMarkerInfRawBudget m (D.eval E)+1)+1:=by
  simp [physicalInfBudgetPoly,cadMarkerInfRawBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval]
  congr 1

def physicalOrderBudgetPoly (m:ℕ)(D:ℕ[X]):ℕ→ℕ[X]
  | 0 => X
  | j+1 => (cadExistBlockBudgetPoly (m+1) 2).comp (X+physicalOrderBudgetPoly m D j+physicalInfBudgetPoly m D+2)

theorem physicalOrderBudgetPoly_eval (m:ℕ)(D:ℕ[X])(j E:ℕ):
    (physicalOrderBudgetPoly m D j).eval E=physicalOrderedMarkerBudget m (D.eval E) E j:=by
  induction j with
  | zero=>simp [physicalOrderBudgetPoly,physicalOrderedMarkerBudget]
  | succ j ih=>simp [physicalOrderBudgetPoly,physicalOrderedMarkerBudget,Polynomial.eval_comp,cadExistBlockBudgetPoly_eval,physicalInfBudgetPoly_eval,ih,cadMarkerOrderedRawBudget]

def physicalMarkHeightBudgetPoly (m n s:ℕ):ℕ[X]:=
  X+∑j∈Finset.range (s*(n+1)^2+1),physicalOrderBudgetPoly m (physicalMarkerUnionBudgetPoly m n s) j

theorem physicalMarkHeightBudgetPoly_ge_base (m n s E:ℕ):E≤(physicalMarkHeightBudgetPoly m n s).eval E:=by
  unfold physicalMarkHeightBudgetPoly
  simp [Polynomial.eval_finsetSum]

theorem physicalMarkHeightBudgetPoly_ge_order (m n s E j:ℕ)(hj:j≤s*(n+1)^2):
    physicalOrderedMarkerBudget m ((physicalMarkerUnionBudgetPoly m n s).eval E) E j≤(physicalMarkHeightBudgetPoly m n s).eval E:=by
  unfold physicalMarkHeightBudgetPoly
  rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_finsetSum]
  rw [←physicalOrderBudgetPoly_eval m (physicalMarkerUnionBudgetPoly m n s) j E]
  have H:=Finset.single_le_sum (f:=fun j=>(physicalOrderBudgetPoly m (physicalMarkerUnionBudgetPoly m n s) j).eval E)
    (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact H.trans (Nat.le_add_left _ _)

def physicalMarkPredicateBudgetPoly (m n s:ℕ):ℕ[X]:=
  (cadExistBlockBudgetPoly m 2).comp (2*physicalMarkHeightBudgetPoly m n s+3)

theorem physicalMarkPredicateBudgetPoly_eval (m n s E:ℕ):
    (physicalMarkPredicateBudgetPoly m n s).eval E=cadExistBlockBudget m 2 (2*(physicalMarkHeightBudgetPoly m n s).eval E+3):=by
  simp [physicalMarkPredicateBudgetPoly,Polynomial.eval_comp,cadExistBlockBudgetPoly_eval]

def physicalMarkChangeBudgetPoly (n s:ℕ):ℕ[X]:=4*(physicalMarkPredicateBudgetPoly 1 n s)^2

end
end R604
