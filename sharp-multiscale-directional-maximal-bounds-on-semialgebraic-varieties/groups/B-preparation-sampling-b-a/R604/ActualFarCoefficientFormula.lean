module
public import R604.PublicPaperVocabulary
public import R604.ActualNearMarkerJoint

@[expose] public section
namespace R604
open Set Filter Polynomial MvPolynomial
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: FarCoefficientSlots
-- Source declaration relocated unchanged to PublicPaperVocabulary: FarCoefficientDim

-- Source declaration relocated unchanged to PublicPaperVocabulary: farCoeffOld
-- Source declaration relocated unchanged to PublicPaperVocabulary: farCoeffLinear
def farCoeffPack {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(v:MarkerLinearSlots n (b+1)→ℝ):FarCoefficientSlots n b→ℝ:=Sum.elim w v

theorem farCoeffPack_old {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(v:MarkerLinearSlots n (b+1)→ℝ):
    farCoeffOld (farCoeffPack w v)=w:=rfl
theorem farCoeffPack_linear {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(v:MarkerLinearSlots n (b+1)→ℝ):
    farCoeffLinear (farCoeffPack w v)=v:=rfl

-- Source declaration relocated unchanged to PublicPaperVocabulary: farCoeffBaseY
-- Source declaration relocated unchanged to PublicPaperVocabulary: farCoeffBaseT
-- Source declaration relocated unchanged to PublicPaperVocabulary: farCoeffNamedX
-- Source declaration relocated unchanged to PublicPaperVocabulary: farCoeffNamedU
-- Source declaration relocated unchanged to PublicPaperVocabulary: farCoeffNamedA
-- Source declaration relocated unchanged to PublicPaperVocabulary: farCoeffNamedOldU

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadFarCoeffOldSubst

theorem cadFarCoeffOldSubst_degree (m n b:ℕ)(i:Fin (FarWitnessDim m n b)):
    (cadFarCoeffOldSubst m n b i).totalDegree≤1:=by
  induction i using Fin.addCases with
  | left i=>simp [cadFarCoeffOldSubst]
  | right i=>simpa [cadFarCoeffOldSubst] using (namedCoordinate_degree (m:=m+3) (.inl ((Fintype.equivFin (FarWitnessSlots n b)).symm i):FarCoefficientSlots n b))

theorem cadFarCoeffOldSubst_eval {m n b:ℕ}(y:Ambient m)(a c t:ℝ)(w:FarCoefficientSlots n b→ℝ):
    saPolynomialMap (cadFarCoeffOldSubst m n b) (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint w))=
      concatAmbient (cadTuplePoint y ![a,c]) (namedPoint (farCoeffOld w)):=by
  ext i
  induction i using Fin.addCases with
  | right i=>
    simp only [saPolynomialMap,PiLp.toLp_apply,cadFarCoeffOldSubst,Fin.addCases_right]
    rw [namedCoordinate_eval]
    simp [concatAmbient,namedPoint,farCoeffOld]
  | left i=>
    simp only [saPolynomialMap,PiLp.toLp_apply,cadFarCoeffOldSubst,Fin.addCases_left,saEval,MvPolynomial.eval_X,concatAmbient]
    change cadTuplePoint y ![a,c,t] i.castSucc=cadTuplePoint y ![a,c] i
    induction i using Fin.addCases with
    | left j=>
      rw [show (Fin.castAdd 2 j).castSucc=Fin.castAdd 3 j by rfl,cadTuplePoint_base,cadTuplePoint_base]
    | right j=>
      have h:(Fin.natAdd m j).castSucc=Fin.natAdd m j.castSucc:=Fin.ext rfl
      rw [h,cadTuplePoint_suffix,cadTuplePoint_suffix]
      fin_cases j <;> rfl

theorem farCoeffBaseY_eval {m n b:ℕ}(y:Ambient m)(a c t:ℝ)(w:FarCoefficientSlots n b→ℝ):
    cadVectorEval (farCoeffBaseY (m:=m) (n:=n) (b:=b)) (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint w))=y:=by
  ext i
  simp only [cadVectorEval,farCoeffBaseY,PiLp.toLp_apply,saEval,MvPolynomial.eval_X,concatAmbient,Fin.addCases_left]
  exact cadTuplePoint_base y ![a,c,t] i

theorem farCoeffBaseT_eval {m n b:ℕ}(y:Ambient m)(a c t:ℝ)(w:FarCoefficientSlots n b→ℝ):
    saEval (farCoeffBaseT (m:=m) (n:=n) (b:=b)) (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint w))=t:=by
  simp only [farCoeffBaseT,saEval,MvPolynomial.eval_X,concatAmbient,PiLp.toLp_apply,Fin.addCases_left]
  change cadTuplePoint y ![a,c,t] (Fin.natAdd m (2:Fin 3))=t
  rw [cadTuplePoint_suffix];rfl

theorem farCoeffNamedX_eval {m n b:ℕ}(y:Ambient m)(a c t:ℝ)(w:FarCoefficientSlots n b→ℝ):
    cadVectorEval (farCoeffNamedX (m:=m)) (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint w))=markerReadX (farCoeffLinear w):=by
  ext i;simp [cadVectorEval,farCoeffNamedX,namedCoordinate_eval,markerReadX,farCoeffLinear]
theorem farCoeffNamedU_eval {m n b:ℕ}(y:Ambient m)(a c t:ℝ)(w:FarCoefficientSlots n b→ℝ)(j:Fin (b+1)):
    cadVectorEval (farCoeffNamedU (m:=m) j) (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint w))=markerReadU (farCoeffLinear w) j:=by
  ext i;simp [cadVectorEval,farCoeffNamedU,namedCoordinate_eval,markerReadU,farCoeffLinear]
theorem farCoeffNamedA_eval {m n b:ℕ}(y:Ambient m)(a c t:ℝ)(w:FarCoefficientSlots n b→ℝ)(j:Fin (b+1)):
    saEval (farCoeffNamedA (m:=m) j) (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint w))=markerReadA (farCoeffLinear w) j:=by
  simp [farCoeffNamedA,namedCoordinate_eval,markerReadA,farCoeffLinear]
theorem farCoeffNamedOldU_eval {m n b:ℕ}(y:Ambient m)(a c t:ℝ)(w:FarCoefficientSlots n b→ℝ)(j:Fin (b+1)):
    cadVectorEval (farCoeffNamedOldU (m:=m) j) (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint w))=farBasisRead (farCoeffOld w) (Fin.last b) j:=by
  ext i;simp [cadVectorEval,farCoeffNamedOldU,namedCoordinate_eval,farBasisRead,farCoeffOld]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadFarCoefficientFormula

theorem cadFarCoefficientFormula_exact {m n b:ℕ}(G:SAExpr (FarWitnessDim m n b))(A0:SAExpr ((m+1)+n))
    (y:Ambient m)(a c t:ℝ)(w:FarCoefficientSlots n b→ℝ):
    (cadFarCoefficientFormula G A0).holds (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint w))↔
      G.holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint (farCoeffOld w)))∧
      A0.holds (concatAmbient (cadTuplePoint y ![t]) (markerReadX (farCoeffLinear w)))∧
      (∀j:Fin (b+1),markerReadU (farCoeffLinear w) j=farBasisRead (farCoeffOld w) (Fin.last b) j)∧
      markerReadX (farCoeffLinear w)=∑j:Fin (b+1),markerReadA (farCoeffLinear w) j • markerReadU (farCoeffLinear w) j:=by
  unfold cadFarCoefficientFormula
  simp only [SAExpr.holds,SAExpr.subst_holds,cadFarCoeffOldSubst_eval,cadColumnSubst_eval,SAExpr.fixedAll_exact,
    cadVectorEqualFormula_exact,cadLinearRepresentationFormula_exact,farCoeffBaseY_eval,farCoeffBaseT_eval,
    farCoeffNamedX_eval,farCoeffNamedU_eval,farCoeffNamedA_eval,farCoeffNamedOldU_eval]

end
end R604
