module
public import R604.PublicPaperVocabulary
public import R604.HelperPlanePluckerCone
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: pluckerChartMatrix

theorem pluckerChartMatrix_actual {n d:ℕ}(b:Fin d↪Fin n)(J:Matrix (Fin n) (Fin d) ℝ)
    (hJ:J.submatrix b id=1):
    pluckerChartMatrix b (actualPluckerVector J)=J:=by
  ext i j
  rw [pluckerChartMatrix,actualPluckerVector_coord,actualPlucker_replace_row b J hJ]

def pluckerChartPolynomials {n d:ℕ}(b:Fin d↪Fin n):
    Matrix (Fin n) (Fin d) (MvPolynomial (Fin (pluckerCount n d)) ℝ):=
  fun i j=>X (pluckerIndex n d (Function.update b j i))

def pluckerChartExactFormula {n d:ℕ}(b:Fin d↪Fin n):SAExpr (pluckerCount n d):=
  SAExpr.fixedAll (fun t:Fin (pluckerCount n d)=>
    .eqZero (X t-((pluckerChartPolynomials b).submatrix ((pluckerIndex n d).symm t) id).det))

theorem pluckerChartExactFormula_exact {n d:ℕ}(b:Fin d↪Fin n)(q:Ambient (pluckerCount n d)):
    (pluckerChartExactFormula b).holds q↔q=actualPluckerVector (pluckerChartMatrix b q):=by
  unfold pluckerChartExactFormula
  rw [SAExpr.fixedAll_exact]
  have hD:∀t:Fin (pluckerCount n d),
      saEval (X t-((pluckerChartPolynomials b).submatrix ((pluckerIndex n d).symm t) id).det) q=
      q t-actualPluckerVector (pluckerChartMatrix b q) t:=by
    intro t
    unfold saEval actualPluckerVector actualPlucker
    rw [map_sub,eval_X,RingHom.map_det]
    congr 2
    ext i j
    simp [pluckerChartPolynomials,pluckerChartMatrix]
  constructor
  · intro H
    ext t
    have h:saEval _ q=0:=H t
    rw [hD] at h
    exact sub_eq_zero.mp h
  · intro H t
    change saEval _ _=0
    rw [hD,sub_eq_zero]
    exact congrArg (fun v:Ambient (pluckerCount n d)=>v t) H

def pluckerGraphSubst {n d:ℕ}(b:Fin d↪Fin n):
    Fin (n*n+d*n)→MvPolynomial (Fin (pluckerCount n d+n*n)) ℝ:=
  Fin.addCases (fun i=>X (Fin.natAdd (pluckerCount n d) i))
    (fun j=> let t:=finProdFinEquiv.symm j
      X (Fin.castAdd (n*n) (pluckerIndex n d (Function.update b t.1 t.2))))

theorem pluckerGraphSubst_eval {n d:ℕ}(b:Fin d↪Fin n)(q:Ambient (pluckerCount n d))(x:Ambient (n*n)):
    saPolynomialMap (pluckerGraphSubst b) (concatAmbient q x)=
      concatAmbient x (markerGroupEncode (actualGraphVectors (pluckerChartMatrix b q))):=by
  ext i
  induction i using Fin.addCases with
  | left i=>simp [pluckerGraphSubst,saPolynomialMap,saEval,concatAmbient]
  | right j=>
    simp only [pluckerGraphSubst,Fin.addCases_right,saPolynomialMap,PiLp.toLp_apply,concatAmbient]
    change saEval _ _=pluckerChartMatrix b q (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1
    simp [saEval,pluckerChartMatrix,concatAmbient]

theorem pluckerGraphSubst_exact {n d:ℕ}(b:Fin d↪Fin n)(q:Ambient (pluckerCount n d))(x:Ambient (n*n)):
    ((planeGraphProjectionRelationFormula b).subst (pluckerGraphSubst b)).holds (concatAmbient q x)↔
      IsPlaneProjection d (unflattenPlane x)∧ActualPlaneGraphChart (unflattenPlane x) b (pluckerChartMatrix b q):=by
  rw [SAExpr.subst_holds,pluckerGraphSubst_eval,planeGraphProjectionRelationFormula_exact,unflattenPlaneGraph_encode]

end
end R604
