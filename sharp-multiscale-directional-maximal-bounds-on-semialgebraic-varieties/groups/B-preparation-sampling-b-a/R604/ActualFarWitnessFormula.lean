module
public import R604.PublicPaperVocabulary
public import R604.ActualFarWitnessSlots

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: FarWitnessDim

def farBaseY {m n b:ℕ}(i:Fin m):MvPolynomial (Fin (FarWitnessDim m n b)) ℝ:=
  MvPolynomial.X (Fin.castAdd _ (Fin.castAdd 2 i))

def farBaseL {m n b:ℕ}:MvPolynomial (Fin (FarWitnessDim m n b)) ℝ:=
  MvPolynomial.X (Fin.castAdd _ (Fin.natAdd m (0:Fin 2)))

def farBaseR {m n b:ℕ}:MvPolynomial (Fin (FarWitnessDim m n b)) ℝ:=
  MvPolynomial.X (Fin.castAdd _ (Fin.natAdd m (1:Fin 2)))

def farBaseMid {m n b:ℕ}:MvPolynomial (Fin (FarWitnessDim m n b)) ℝ:=
  MvPolynomial.C (1/2:ℝ)*(farBaseL+farBaseR)

theorem farBaseY_eval {m n b:ℕ}(y:Ambient m)(a c:ℝ)(w:FarWitnessSlots n b→ℝ):
    cadVectorEval (farBaseY (m:=m) (n:=n) (b:=b)) (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))=y:=by
  ext i
  simp only [cadVectorEval,farBaseY,PiLp.toLp_apply,saEval,MvPolynomial.eval_X,concatAmbient,Fin.addCases_left]
  exact cadTuplePoint_base y ![a,c] i

theorem farBaseL_eval {m n b:ℕ}(y:Ambient m)(a c:ℝ)(w:FarWitnessSlots n b→ℝ):
    saEval (farBaseL (m:=m) (n:=n) (b:=b)) (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))=a:=by
  simp only [farBaseL,saEval,MvPolynomial.eval_X,concatAmbient,PiLp.toLp_apply,Fin.addCases_left]
  change cadTuplePoint y ![a,c] (Fin.natAdd m (0:Fin 2))=a
  rw [cadTuplePoint_suffix];rfl

theorem farBaseR_eval {m n b:ℕ}(y:Ambient m)(a c:ℝ)(w:FarWitnessSlots n b→ℝ):
    saEval (farBaseR (m:=m) (n:=n) (b:=b)) (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))=c:=by
  simp only [farBaseR,saEval,MvPolynomial.eval_X,concatAmbient,PiLp.toLp_apply,Fin.addCases_left]
  change cadTuplePoint y ![a,c] (Fin.natAdd m (1:Fin 2))=c
  rw [cadTuplePoint_suffix];rfl

theorem farBaseMid_eval {m n b:ℕ}(y:Ambient m)(a c:ℝ)(w:FarWitnessSlots n b→ℝ):
    saEval (farBaseMid (m:=m) (n:=n) (b:=b)) (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))=(a+c)/2:=by
  unfold farBaseMid
  rw [show saEval (MvPolynomial.C (1/2:ℝ)*(farBaseL+farBaseR)) (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))=
    (1/2:ℝ)*(saEval farBaseL (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))+
      saEval farBaseR (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))) from by simp [saEval],
    farBaseL_eval,farBaseR_eval]
  ring

def cadFarWitnessFormula {m n b:ℕ}(A:ℕ→SAExpr ((m+1)+n))
    (B:ℕ→SAExpr (AffineColumnParameters m n+5)):SAExpr (FarWitnessDim m n b):=
  .conj
    (SAExpr.fixedAll (fun k:Fin (b+1)=>(A (b-k.val)).subst
      (cadColumnSubst farBaseY farBaseMid (farNamedMid (m:=m+2) k))))
    (.conj
      (cadVectorEqualFormula (farNamedBasis (m:=m+2) (0:Fin (b+1)) 0) (farNamedMid (m:=m+2) 0))
      (SAExpr.fixedAll (fun k:Fin b=>cadFarFormationFormula (B (b-(k.val+1))) farBaseY farBaseL farBaseR
        (farNamedMid (m:=m+2) k.succ)
        (farNamedBasis (m:=m+2) k.castSucc) (farNamedDual (m:=m+2) k)
        (farNamedAlpha (m:=m+2) k) (farNamedChoice (m:=m+2) k) (farNamedBasis (m:=m+2) k.succ))))

def FarWitnessRelation {m n b:ℕ}(A:ℕ→SAExpr ((m+1)+n))
    (B:ℕ→SAExpr (AffineColumnParameters m n+5))
    (y:Ambient m)(a c:ℝ)(w:FarWitnessSlots n b→ℝ):Prop:=
  (∀k:Fin (b+1),(A (b-k.val)).holds (concatAmbient (cadTuplePoint y ![(a+c)/2]) (farMidRead w k)))∧
  farBasisRead w 0 0=farMidRead w 0∧
  ∀k:Fin b,
    (∀i:Fin (k.val+1),
      farDualRead w k i=farBasisLinearMap (farBasisRead w k.castSucc) (farAlphaRead w k i)∧
      (∀j:Fin (k.val+1),⟪farBasisRead w k.castSucc j,farDualRead w k i⟫_ℝ=if i=j then 1 else 0)∧
      (B (b-(k.val+1))).holds (cadTuplePoint (cadAffineParameterPoint y (farDualRead w k i)
        (-⟪farDualRead w k i,farMidRead w k.succ⟫_ℝ)) ![a,c,a,c,farChoiceRead w k i]))∧
    farBasisRead w k.succ 0=farMidRead w k.succ+∑i:Fin (k.val+1),farChoiceRead w k i • farBasisRead w k.castSucc i∧
    ∀i:Fin (k.val+1),farBasisRead w k.succ i.succ=farBasisRead w k.castSucc i

theorem cadFarWitnessFormula_exact {m n b:ℕ}(A:ℕ→SAExpr ((m+1)+n))
    (B:ℕ→SAExpr (AffineColumnParameters m n+5))
    (y:Ambient m)(a c:ℝ)(w:FarWitnessSlots n b→ℝ):
    (cadFarWitnessFormula (b:=b) A B).holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))↔
      FarWitnessRelation A B y a c w:=by
  unfold cadFarWitnessFormula FarWitnessRelation
  simp only [SAExpr.holds,SAExpr.fixedAll_exact,SAExpr.subst_holds,cadColumnSubst_eval,cadVectorEqualFormula_exact,
    cadFarFormationFormula_exact,farBaseY_eval,farBaseMid_eval,farBaseL_eval,farBaseR_eval,
    farNamedMid_eval,farNamedBasis_eval,farNamedDual_eval,farNamedAlpha_eval,farNamedChoice_eval]
  rfl

end
end R604
