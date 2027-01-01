module
public import R604.ActualLinearRepresentationFormula
public import R604.ActualFarUniformTranslation

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadColumnSubst {M m n:ℕ}(Y:Fin m→MvPolynomial (Fin M) ℝ)
    (t:MvPolynomial (Fin M) ℝ)(V:Fin n→MvPolynomial (Fin M) ℝ):
    Fin ((m+1)+n)→MvPolynomial (Fin M) ℝ:=
  Fin.addCases (Fin.lastCases t Y) V

theorem cadColumnSubst_degree {M m n L:ℕ}(Y:Fin m→MvPolynomial (Fin M) ℝ)
    (t:MvPolynomial (Fin M) ℝ)(V:Fin n→MvPolynomial (Fin M) ℝ)
    (hY:∀i,(Y i).totalDegree≤L)(ht:t.totalDegree≤L)(hV:∀i,(V i).totalDegree≤L)
    (i:Fin ((m+1)+n)):(cadColumnSubst Y t V i).totalDegree≤L:=by
  induction i using Fin.addCases with
  | right i=>simpa [cadColumnSubst] using hV i
  | left i=>induction i using Fin.lastCases <;> simp_all [cadColumnSubst]

theorem cadColumnSubst_eval {M m n:ℕ}(Y:Fin m→MvPolynomial (Fin M) ℝ)
    (t:MvPolynomial (Fin M) ℝ)(V:Fin n→MvPolynomial (Fin M) ℝ)(x:Ambient M):
    saPolynomialMap (cadColumnSubst Y t V) x=
      concatAmbient (cadTuplePoint (cadVectorEval Y x) ![saEval t x]) (cadVectorEval V x):=by
  ext i
  induction i using Fin.addCases with
  | right i=>simp [saPolynomialMap,cadColumnSubst,concatAmbient,cadVectorEval]
  | left i=>
    induction i using Fin.lastCases with
    | last=>
      simp only [saPolynomialMap,PiLp.toLp_apply,cadColumnSubst,Fin.addCases_left,Fin.lastCases_last,concatAmbient]
      change saEval t x=cadTuplePoint (cadVectorEval Y x) ![saEval t x] (Fin.last m)
      rw [show Fin.last m=Fin.natAdd m (0:Fin 1) by rfl,cadTuplePoint_suffix]
      rfl
    | cast i=>
      simp only [saPolynomialMap,PiLp.toLp_apply,cadColumnSubst,Fin.addCases_left,Fin.lastCases_castSucc,concatAmbient]
      change saEval (Y i) x=cadTuplePoint (cadVectorEval Y x) ![saEval t x] i.castSucc
      rw [show i.castSucc=Fin.castAdd 1 i by rfl,cadTuplePoint_base]
      rfl

def cadFarWitnessSubst {M m n:ℕ}(Y:Fin m→MvPolynomial (Fin M) ℝ)
    (V:Fin n→MvPolynomial (Fin M) ℝ)(q:MvPolynomial (Fin M) ℝ)
    (T:Fin 5→MvPolynomial (Fin M) ℝ):Fin (AffineColumnParameters m n+5)→MvPolynomial (Fin M) ℝ:=
  Fin.addCases (Fin.lastCases q (Fin.addCases Y V)) T

theorem cadFarWitnessSubst_degree {M m n L:ℕ}(Y:Fin m→MvPolynomial (Fin M) ℝ)
    (V:Fin n→MvPolynomial (Fin M) ℝ)(q:MvPolynomial (Fin M) ℝ)
    (T:Fin 5→MvPolynomial (Fin M) ℝ)(hY:∀i,(Y i).totalDegree≤L)
    (hV:∀i,(V i).totalDegree≤L)(hq:q.totalDegree≤L)(hT:∀i,(T i).totalDegree≤L)
    (i:Fin (AffineColumnParameters m n+5)):(cadFarWitnessSubst Y V q T i).totalDegree≤L:=by
  induction i using Fin.addCases with
  | right i=>simpa [cadFarWitnessSubst] using hT i
  | left i=>
    induction i using Fin.lastCases with
    | last=>simpa [cadFarWitnessSubst] using hq
    | cast i=>
      simp only [cadFarWitnessSubst,Fin.addCases_left,Fin.lastCases_castSucc]
      induction i using Fin.addCases <;> simp_all

theorem cadFarWitnessSubst_eval {M m n:ℕ}(Y:Fin m→MvPolynomial (Fin M) ℝ)
    (V:Fin n→MvPolynomial (Fin M) ℝ)(q:MvPolynomial (Fin M) ℝ)
    (T:Fin 5→MvPolynomial (Fin M) ℝ)(x:Ambient M):
    saPolynomialMap (cadFarWitnessSubst Y V q T) x=
      cadTuplePoint (cadAffineParameterPoint (cadVectorEval Y x) (cadVectorEval V x) (saEval q x))
        (fun j=>saEval (T j) x):=by
  ext i
  induction i using Fin.addCases with
  | right i=>simp [saPolynomialMap,cadFarWitnessSubst,cadTuplePoint_suffix]
  | left i=>
    rw [cadTuplePoint_base]
    induction i using Fin.lastCases with
    | last=>
      simp [saPolynomialMap,cadFarWitnessSubst,cadAffineParameterPoint,concatAmbient_last]
    | cast i=>
      simp only [saPolynomialMap,PiLp.toLp_apply,cadFarWitnessSubst,Fin.addCases_left,Fin.lastCases_castSucc]
      rw [show i.castSucc=Fin.castAdd 1 i by rfl]
      simp only [cadAffineParameterPoint,concatAmbient,PiLp.toLp_apply,Fin.addCases_left]
      induction i using Fin.addCases <;> simp [cadVectorEval]

end
end R604
