module
public import R604.ActualTranslationWitnessSyntax

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadTranslationWitnessProjectOne {n D E F:ℕ}(A:SAExpr (n+2))(B:SAExpr (n+5))(Z:SAExpr (n+1))
    (hA:A.size≤D∧A.degree≤D)(hB:B.size≤E∧B.degree≤E)(hZ:Z.size≤F∧Z.degree≤F):SAExpr (n+6):=
  cadExistsFormula (cadTranslationWitnessMatrix A B Z) (cadTranslationWitnessMatrix_bound A B Z hA hB hZ).1 (cadTranslationWitnessMatrix_bound A B Z hA hB hZ).2

theorem cadTranslationWitnessProjectOne_bound {n D E F:ℕ}(A:SAExpr (n+2))(B:SAExpr (n+5))(Z:SAExpr (n+1))
    (hA:A.size≤D∧A.degree≤D)(hB:B.size≤E∧B.degree≤E)(hZ:Z.size≤F∧Z.degree≤F):
    (cadTranslationWitnessProjectOne A B Z hA hB hZ).size≤cadQEBudget (n+6) (2*D+E+2*F+12)∧
    (cadTranslationWitnessProjectOne A B Z hA hB hZ).degree≤cadQEBudget (n+6) (2*D+E+2*F+12):=cadExistsFormula_bound _ _ _

def cadTranslationWitnessFormula {n D E F:ℕ}(A:SAExpr (n+2))(B:SAExpr (n+5))(Z:SAExpr (n+1))
    (hA:A.size≤D∧A.degree≤D)(hB:B.size≤E∧B.degree≤E)(hZ:Z.size≤F∧Z.degree≤F):SAExpr (n+5):=
  cadExistsFormula (cadTranslationWitnessProjectOne A B Z hA hB hZ) (cadTranslationWitnessProjectOne_bound A B Z hA hB hZ).1 (cadTranslationWitnessProjectOne_bound A B Z hA hB hZ).2

def cadTranslationWitnessBudget (n D E F:ℕ):ℕ:=cadQEBudget (n+5) (cadQEBudget (n+6) (2*D+E+2*F+12))

theorem cadTranslationWitnessFormula_bound {n D E F:ℕ}(A:SAExpr (n+2))(B:SAExpr (n+5))(Z:SAExpr (n+1))
    (hA:A.size≤D∧A.degree≤D)(hB:B.size≤E∧B.degree≤E)(hZ:Z.size≤F∧Z.degree≤F):
    (cadTranslationWitnessFormula A B Z hA hB hZ).size≤cadTranslationWitnessBudget n D E F∧
    (cadTranslationWitnessFormula A B Z hA hB hZ).degree≤cadTranslationWitnessBudget n D E F:=cadExistsFormula_bound _ _ _

theorem cadTranslationWitnessFormula_exact {n D E F:ℕ}(A:SAExpr (n+2))(B:SAExpr (n+5))(Z:SAExpr (n+1))
    (hA:A.size≤D∧A.degree≤D)(hB:B.size≤E∧B.degree≤E)(hZ:Z.size≤F∧Z.degree≤F)
    (y:Ambient n)(a c l r q:ℝ):
    (cadTranslationWitnessFormula A B Z hA hB hZ).holds (cadTuplePoint y ![a,c,l,r,q])↔
      ∃α β:ℝ,(Z.holds (concatAmbient y (scalarPoint α))∨α=a∨α=c)∧(Z.holds (concatAmbient y (scalarPoint β))∨β=a∨β=c)∧
        (A.holds (cadTuplePoint y ![α,q])∨A.holds (cadTuplePoint y ![(α+β)/2,q])∨B.holds (cadTuplePoint y ![α,β,l,r,q])):=by
  unfold cadTranslationWitnessFormula
  rw [cadExistsFormula_exact]
  apply exists_congr
  intro α
  unfold cadTranslationWitnessProjectOne
  rw [cadExistsFormula_exact]
  apply exists_congr
  intro β
  rw [cadTuplePoint_append,cadTuplePoint_append,cadTranslationWitnessMatrix_exact]
  rfl

end
end R604
