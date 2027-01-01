module
public import R604.PublicPaperVocabulary
public import R604.ActualCADFormulaBinders

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadTuplePoint

theorem cadTuplePoint_base {n k:ℕ}(y:Ambient n)(v:Fin k→ℝ)(i:Fin n):
    cadTuplePoint y v (Fin.castAdd k i)=y i:=by simp [cadTuplePoint,concatAmbient]

theorem cadTuplePoint_suffix {n k:ℕ}(y:Ambient n)(v:Fin k→ℝ)(i:Fin k):
    cadTuplePoint y v (Fin.natAdd n i)=v i:=by simp [cadTuplePoint,concatAmbient]

theorem cadTuplePoint_append {n k:ℕ}(y:Ambient n)(v:Fin k→ℝ)(t:ℝ):
    concatAmbient (cadTuplePoint y v) (scalarPoint t)=cadTuplePoint y (Fin.lastCases t v):=by
  rw [cadTuplePoint,concatAmbient_assoc_last]
  congr 1
  ext i
  induction i using Fin.lastCases <;> simp [concatAmbient_last,concatAmbient_cast]

def cadTupleSelect {n k l:ℕ}(e:Fin l→Fin k):Fin (n+l)→MvPolynomial (Fin (n+k)) ℝ:=
  Fin.addCases (fun i=>MvPolynomial.X (Fin.castAdd k i)) (fun i=>MvPolynomial.X (Fin.natAdd n (e i)))

theorem cadTupleSelect_degree {n k l:ℕ}(e:Fin l→Fin k)(i:Fin (n+l)):
    (cadTupleSelect (n:=n) e i).totalDegree≤1:=by
  induction i using Fin.addCases <;> simp [cadTupleSelect]

theorem cadTupleSelect_eval {n k l:ℕ}(e:Fin l→Fin k)(y:Ambient n)(v:Fin k→ℝ):
    saPolynomialMap (cadTupleSelect e) (cadTuplePoint y v)=cadTuplePoint y (v∘e):=by
  ext i
  induction i using Fin.addCases with
  | left j=>simp [saPolynomialMap,saEval,cadTupleSelect,cadTuplePoint_base]
  | right j=>simp [saPolynomialMap,saEval,cadTupleSelect,cadTuplePoint_suffix]

theorem cadTupleSelectExpr_exact {n k l:ℕ}(e:Fin l→Fin k)(a:SAExpr (n+l))(y:Ambient n)(v:Fin k→ℝ):
    (a.subst (cadTupleSelect e)).holds (cadTuplePoint y v)↔a.holds (cadTuplePoint y (v∘e)):=by
  rw [SAExpr.subst_holds,cadTupleSelect_eval]

def cadTupleVar {n k:ℕ}(i:Fin k):MvPolynomial (Fin (n+k)) ℝ:=MvPolynomial.X (Fin.natAdd n i)

theorem cadTupleVar_eval {n k:ℕ}(i:Fin k)(y:Ambient n)(v:Fin k→ℝ):
    saEval (cadTupleVar i) (cadTuplePoint y v)=v i:=by simp [cadTupleVar,saEval,cadTuplePoint_suffix]

theorem cadTupleVar_degree {n k:ℕ}(i:Fin k):(cadTupleVar (n:=n) i).totalDegree≤1:=by simp [cadTupleVar]

end
end R604
