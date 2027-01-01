module
public import R604.ActualMonotoneTranslationReceiver

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadTranslationTupleSubst {n:ℕ}(right:Bool):Fin (n+4)→MvPolynomial (Fin (n+5)) ℝ:=
  Fin.addCases (fun i=>MvPolynomial.X (Fin.castAdd 5 i))
    ![cadTupleVar 0,cadTupleVar 1,if right then cadTupleVar 3 else -cadTupleVar 2,cadTupleVar 4]

theorem cadTranslationTupleSubst_degree {n:ℕ}(right:Bool)(i:Fin (n+4)):
    (cadTranslationTupleSubst (n:=n) right i).totalDegree≤1:=by
  induction i using Fin.addCases with
  | left i=>simp [cadTranslationTupleSubst]
  | right i=>
    fin_cases i <;> simp [cadTranslationTupleSubst,cadTupleVar_degree]
    cases right <;> simp [cadTupleVar_degree]

theorem cadTranslationTupleSubst_eval {n:ℕ}(right:Bool)(y:Ambient n)(a c l r z:ℝ):
    saPolynomialMap (cadTranslationTupleSubst right) (cadTuplePoint y ![a,c,l,r,z])=
    concatAmbient (cadTuplePoint y ![a,c,if right then r else -l]) (scalarPoint z):=by
  rw [cadTuplePoint_append]
  ext i
  induction i using Fin.addCases with
  | left i=>simp [saPolynomialMap,saEval,cadTranslationTupleSubst,cadTuplePoint_base]
  | right i=>
    fin_cases i <;> cases right <;> simp [saPolynomialMap,saEval,cadTranslationTupleSubst,cadTuplePoint_suffix,cadTupleVar] <;> rfl

theorem cadTranslationTupleSubst_exact {n:ℕ}(B:SAExpr (n+4))(right:Bool)(y:Ambient n)(a c l r z:ℝ):
    (B.subst (cadTranslationTupleSubst right)).holds (cadTuplePoint y ![a,c,l,r,z])↔
      B.holds (concatAmbient (cadTuplePoint y ![a,c,if right then r else -l]) (scalarPoint z)):=by
  rw [SAExpr.subst_holds,cadTranslationTupleSubst_eval]

def cadInverseTranslationFormula {n:ℕ}(Bplus Bminus R:SAExpr (n+4)):SAExpr (n+5):=
  .disj (.eqZero (cadTupleVar 4))
    (.disj (Bplus.subst (cadTranslationTupleSubst false)) (.disj (Bminus.subst (cadTranslationTupleSubst true)) (R.subst (cadTranslationTupleSubst false))))

theorem cadInverseTranslationFormula_bound {n C E:ℕ}(Bplus Bminus R:SAExpr (n+4))
    (hPlus:Bplus.size≤C∧Bplus.degree≤C)(hMinus:Bminus.size≤C∧Bminus.degree≤C)(hR:R.size≤E∧R.degree≤E):
    (cadInverseTranslationFormula Bplus Bminus R).size≤2*C+E+4∧(cadInverseTranslationFormula Bplus Bminus R).degree≤2*C+E+4:=by
  have H1:=(Bplus.subst_degree (cadTranslationTupleSubst false) (cadTranslationTupleSubst_degree false) (L:=1)).trans (by simpa using hPlus.2)
  have H2:=(Bminus.subst_degree (cadTranslationTupleSubst true) (cadTranslationTupleSubst_degree true) (L:=1)).trans (by simpa using hMinus.2)
  have H3:=(R.subst_degree (cadTranslationTupleSubst false) (cadTranslationTupleSubst_degree false) (L:=1)).trans (by simpa using hR.2)
  simp only [cadInverseTranslationFormula,SAExpr.size,SAExpr.degree,max_le_iff,SAExpr.subst_size]
  refine ⟨by omega,(cadTupleVar_degree _).trans (by omega),by omega,by omega,by omega⟩

theorem cadInverseTranslationFormula_exact {n:ℕ}(Bplus Bminus R:SAExpr (n+4))(y:Ambient n)(a c l r z:ℝ):
    (cadInverseTranslationFormula Bplus Bminus R).holds (cadTuplePoint y ![a,c,l,r,z])↔
      z=0∨Bplus.holds (concatAmbient (cadTuplePoint y ![a,c,-l]) (scalarPoint z))∨
      Bminus.holds (concatAmbient (cadTuplePoint y ![a,c,r]) (scalarPoint z))∨R.holds (concatAmbient (cadTuplePoint y ![a,c,-l]) (scalarPoint z)):=by
  unfold cadInverseTranslationFormula
  simp only [SAExpr.holds,cadTranslationTupleSubst_exact, Bool.false_eq_true,if_false,if_true]
  change saEval (cadTupleVar (n:=n) (k:=5) 4) (cadTuplePoint y ![a,c,l,r,z])=0∨_↔_
  rw [cadTupleVar_eval]
  rfl

end
end R604
