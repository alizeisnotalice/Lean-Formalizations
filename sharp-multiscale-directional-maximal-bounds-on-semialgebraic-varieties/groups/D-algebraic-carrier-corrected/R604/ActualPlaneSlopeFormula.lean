module
public import R604.ActualPlaneSlopeParam
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def actualSlopeCubeFormula (a k:ℕ):SAExpr (a+k):=
  SAExpr.fixedAll (fun i:Fin k=>
    .conj (.gtZero (1-MvPolynomial.X (Fin.natAdd a i)))
      (.gtZero (MvPolynomial.X (Fin.natAdd a i)+1)))

theorem actualSlopeCubeFormula_exact {a k:ℕ}(x:Ambient a)(z:Ambient k):
    (actualSlopeCubeFormula a k).holds (concatAmbient x z)↔z∈actualSlopeCube k:=by
  unfold actualSlopeCubeFormula
  rw [SAExpr.fixedAll_exact]
  change (∀i:Fin k,0<saEval _ _∧0<saEval _ _)↔_
  have hX:∀i:Fin k,saEval (MvPolynomial.X (Fin.natAdd a i)) (concatAmbient x z)=z i:=by
    intro i; simp [saEval,concatAmbient]
  have h1:saEval (1:MvPolynomial (Fin (a+k)) ℝ) (concatAmbient x z)=1:=by simp [saEval]
  constructor
  · intro H i
    have HH:=H i
    simp only [planeEval_sub,h1,hX] at HH
    have HH2:0<z i+1:=by simpa [saEval,concatAmbient] using HH.2
    exact abs_lt.mpr (by constructor <;> linarith [HH.1])
  · intro H i
    have HH:=abs_lt.mp (H i)
    constructor
    · simp only [planeEval_sub,h1,hX];linarith
    · simpa [saEval,concatAmbient] using (show 0<z i+1 by linarith)

def slopeMatrixSubst {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):
    Fin (n*n+d*n)→MvPolynomial (Fin (n*n+k)) ℝ:=
  Fin.addCases (fun i=>MvPolynomial.X (Fin.castAdd k i))
    (fun j=>let a:=finProdFinEquiv.symm j
      if a.2=e a.1 then 1 else
      if h:∃l:Fin k,s l=a then MvPolynomial.X (Fin.natAdd (n*n) (Classical.choose h)) else 0)

theorem slopeMatrixSubst_eval {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (x:Ambient (n*n))(z:Ambient k):
    saPolynomialMap (slopeMatrixSubst e s) (concatAmbient x z)=
      concatAmbient x (markerGroupEncode (actualGraphVectors (actualSlopeMatrix e s z))):=by
  ext i
  induction i using Fin.addCases with
  | left i=>simp [slopeMatrixSubst,saPolynomialMap,saEval,concatAmbient]
  | right j=>
    simp only [slopeMatrixSubst,Fin.addCases_right,saPolynomialMap,PiLp.toLp_apply,concatAmbient]
    change saEval _ _=_
    change _=actualSlopeMatrix e s z (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1
    unfold actualSlopeMatrix
    split
    · simp [saEval]
    · split <;> simp [saEval,concatAmbient]

def actualPlaneSlopeFormula {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):SAExpr (n*n+k):=
  .conj (actualSlopeCubeFormula (n*n) k) ((planeGraphProjectionRelationFormula e).subst (slopeMatrixSubst e s))

theorem actualPlaneSlopeFormula_exact {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (x:Ambient (n*n))(z:Ambient k):
    (actualPlaneSlopeFormula e s).holds (concatAmbient x z)↔
      z∈actualSlopeCube k ∧ IsPlaneProjection d (unflattenPlane x) ∧
      ActualPlaneGraphChart (unflattenPlane x) e (actualSlopeMatrix e s z):=by
  unfold actualPlaneSlopeFormula
  change (actualSlopeCubeFormula (n*n) k).holds _∧((planeGraphProjectionRelationFormula e).subst _).holds _↔_
  rw [actualSlopeCubeFormula_exact,SAExpr.subst_holds,slopeMatrixSubst_eval,
    planeGraphProjectionRelationFormula_exact,unflattenPlaneGraph_encode]

def swapBlockSubst (a b:ℕ):Fin (a+b)→MvPolynomial (Fin (b+a)) ℝ:=
  Fin.addCases (fun i=>MvPolynomial.X (Fin.natAdd b i)) (fun j=>MvPolynomial.X (Fin.castAdd a j))

theorem swapBlockSubst_eval {a b:ℕ}(x:Ambient a)(z:Ambient b):
    saPolynomialMap (swapBlockSubst a b) (concatAmbient z x)=concatAmbient x z:=by
  ext i
  induction i using Fin.addCases <;> simp [swapBlockSubst,saPolynomialMap,saEval,concatAmbient]

theorem actualPlaneSlopeReverseFormula_exact {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (x:Ambient (n*n))(z:Ambient k):
    ((actualPlaneSlopeFormula e s).subst (swapBlockSubst (n*n) k)).holds (concatAmbient z x)↔
      z∈actualSlopeCube k ∧ IsPlaneProjection d (unflattenPlane x) ∧
      ActualPlaneGraphChart (unflattenPlane x) e (actualSlopeMatrix e s z):=by
  rw [SAExpr.subst_holds,swapBlockSubst_eval,actualPlaneSlopeFormula_exact]
end
end R604
