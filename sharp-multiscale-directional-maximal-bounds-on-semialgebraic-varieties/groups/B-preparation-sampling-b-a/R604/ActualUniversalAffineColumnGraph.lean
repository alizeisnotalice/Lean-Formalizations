module
public import R604.PublicPaperVocabulary
public import R604.ActualAffineColumnQE
public import R604.ActualQuantitativeFiniteVectorGraphs

@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: AffineColumnParameters

def cadAffineParameterPoint {m n:ℕ}(y:Ambient m)(c:Ambient n)(q:ℝ):Ambient (AffineColumnParameters m n):=
  concatAmbient (concatAmbient y c) (scalarPoint q)

def cadUniversalColumnProject (m n:ℕ):
    Fin ((m+1)+n)→MvPolynomial (Fin ((AffineColumnParameters m n+2)+n)) ℝ:=
  Fin.addCases
    (Fin.lastCases
      (MvPolynomial.X (Fin.castAdd n (Fin.natAdd (AffineColumnParameters m n) (0:Fin 2))))
      (fun i=>MvPolynomial.X (Fin.castAdd n (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd n i))))))
    (fun j=>MvPolynomial.X (Fin.natAdd (AffineColumnParameters m n+2) j))

theorem cadUniversalColumnProject_degree (m n:ℕ)(i:Fin ((m+1)+n)):
    (cadUniversalColumnProject m n i).totalDegree≤1:=by
  induction i using Fin.addCases with
  | left i=>induction i using Fin.lastCases <;> simp [cadUniversalColumnProject]
  | right i=>simp [cadUniversalColumnProject]

theorem cadUniversalColumnProject_eval {m n:ℕ}
    (y:Ambient m)(c:Ambient n)(q t z:ℝ)(v:Ambient n):
    saPolynomialMap (cadUniversalColumnProject m n)
      (concatAmbient (cadTuplePoint (cadAffineParameterPoint y c q) ![t,z]) v)=
        concatAmbient (cadTuplePoint y ![t]) v:=by
  ext i
  induction i using Fin.addCases with
  | right i=>simp [saPolynomialMap,saEval,cadUniversalColumnProject,concatAmbient]
  | left i=>
    induction i using Fin.lastCases with
    | last=>
      simp only [saPolynomialMap,PiLp.toLp_apply,saEval,cadUniversalColumnProject,Fin.addCases_left,
        Fin.lastCases_last,MvPolynomial.eval_X,concatAmbient,Fin.addCases_left]
      change cadTuplePoint (cadAffineParameterPoint y c q) ![t,z] (Fin.natAdd (AffineColumnParameters m n) (0:Fin 2))=
        cadTuplePoint y ![t] (Fin.last m)
      rw [show Fin.last m=Fin.natAdd m (0:Fin 1) by rfl,cadTuplePoint_suffix,cadTuplePoint_suffix]
      rfl
    | cast j=>
      simp only [saPolynomialMap,PiLp.toLp_apply,saEval,cadUniversalColumnProject,Fin.addCases_left,
        Fin.lastCases_castSucc,MvPolynomial.eval_X,concatAmbient,Fin.addCases_left]
      change cadTuplePoint (cadAffineParameterPoint y c q) ![t,z] (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd n j)))=
        cadTuplePoint y ![t] j.castSucc
      rw [show j.castSucc=Fin.castAdd 1 j by rfl,cadTuplePoint_base,cadTuplePoint_base]
      simp [cadAffineParameterPoint,concatAmbient]

def cadUniversalAffineEquation (m n:ℕ):MvPolynomial (Fin ((AffineColumnParameters m n+2)+n)) ℝ:=
  MvPolynomial.X (Fin.castAdd n (Fin.natAdd (AffineColumnParameters m n) (1:Fin 2))) -
    (MvPolynomial.X (Fin.castAdd n (Fin.castAdd 2 (Fin.last (m+n))))+
      ∑i:Fin n,MvPolynomial.X (Fin.castAdd n (Fin.castAdd 2 (Fin.castAdd 1 (Fin.natAdd m i))))*
        MvPolynomial.X (Fin.natAdd (AffineColumnParameters m n+2) i))

theorem cadUniversalAffineEquation_degree (m n:ℕ):
    (cadUniversalAffineEquation m n).totalDegree≤2:=by
  unfold cadUniversalAffineEquation
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · simp
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply MvPolynomial.totalDegree_finsetSum_le
      intro i hi
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem cadUniversalAffineEquation_eval {m n:ℕ}
    (y:Ambient m)(c:Ambient n)(q t z:ℝ)(v:Ambient n):
    saEval (cadUniversalAffineEquation m n) (concatAmbient (cadTuplePoint (cadAffineParameterPoint y c q) ![t,z]) v)=
      z-(q+∑i:Fin n,c i*v i):=by
  simp only [cadUniversalAffineEquation,saEval,map_sub,map_add,map_sum,map_mul,MvPolynomial.eval_X]
  have hz:concatAmbient (cadTuplePoint (cadAffineParameterPoint y c q) ![t,z]) v
      (Fin.castAdd n (Fin.natAdd (AffineColumnParameters m n) (1:Fin 2)))=z:=by
    simp only [concatAmbient,PiLp.toLp_apply,Fin.addCases_left]
    change cadTuplePoint (cadAffineParameterPoint y c q) ![t,z] _=z
    rw [cadTuplePoint_suffix]
    rfl
  have hq:concatAmbient (cadTuplePoint (cadAffineParameterPoint y c q) ![t,z]) v
      (Fin.castAdd n (Fin.castAdd 2 (Fin.last (m+n))))=q:=by
    simp only [concatAmbient,PiLp.toLp_apply,Fin.addCases_left]
    change cadTuplePoint (cadAffineParameterPoint y c q) ![t,z] _=q
    rw [cadTuplePoint_base]
    exact concatAmbient_last _ _
  rw [hz,hq]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  · simp only [concatAmbient,PiLp.toLp_apply,Fin.addCases_left]
    change cadTuplePoint (cadAffineParameterPoint y c q) ![t,z] _=c i
    rw [cadTuplePoint_base]
    simp [cadAffineParameterPoint,concatAmbient]
  · simp [concatAmbient]

end
end R604
