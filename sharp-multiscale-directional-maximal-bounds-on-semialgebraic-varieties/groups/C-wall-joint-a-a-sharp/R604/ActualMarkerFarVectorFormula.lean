module
public import R604.ActualMarkerNearVectorGraph

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

abbrev FarVectorSlots (n b:ℕ):=Fin 2 ⊕ FarWitnessSlots n b
abbrev FarVectorDim (m n b:ℕ):=(m+n)+Fintype.card (FarVectorSlots n b)

def farVectorPack {n b:ℕ}(a c:ℝ)(w:FarWitnessSlots n b→ℝ):FarVectorSlots n b→ℝ:=
  Sum.elim ![a,c] w

def farVectorY {m n b:ℕ}(i:Fin m):MvPolynomial (Fin (FarVectorDim m n b)) ℝ:=
  MvPolynomial.X (Fin.castAdd _ (Fin.castAdd n i))
def farVectorValue {m n b:ℕ}(i:Fin n):MvPolynomial (Fin (FarVectorDim m n b)) ℝ:=
  MvPolynomial.X (Fin.castAdd _ (Fin.natAdd m i))
def farVectorEndpoint {m n b:ℕ}(i:Fin 2):MvPolynomial (Fin (FarVectorDim m n b)) ℝ:=
  namedCoordinate (.inl i:FarVectorSlots n b)
def farVectorOld {m n b:ℕ}(i:FarWitnessSlots n b):MvPolynomial (Fin (FarVectorDim m n b)) ℝ:=
  namedCoordinate (.inr i:FarVectorSlots n b)

def cadFarVectorSubst (m n b:ℕ):Fin (FarWitnessDim m n b)→MvPolynomial (Fin (FarVectorDim m n b)) ℝ:=
  Fin.addCases (Fin.addCases farVectorY farVectorEndpoint)
    (fun i=>farVectorOld ((Fintype.equivFin (FarWitnessSlots n b)).symm i))

def cadFarVectorSentinelSubst (m n b:ℕ)(h:Fin 2):Fin (m+1)→MvPolynomial (Fin (FarVectorDim m n b)) ℝ:=
  Fin.lastCases (farVectorEndpoint h) farVectorY

theorem farVectorY_eval {m n b:ℕ}(y:Ambient m)(v:Ambient n)(a c:ℝ)(w:FarWitnessSlots n b→ℝ):
    cadVectorEval (farVectorY (m:=m) (n:=n) (b:=b)) (concatAmbient (concatAmbient y v) (namedPoint (farVectorPack a c w)))=y:=by
  ext i;simp [cadVectorEval,farVectorY,saEval,concatAmbient]
theorem farVectorValue_eval {m n b:ℕ}(y:Ambient m)(v:Ambient n)(a c:ℝ)(w:FarWitnessSlots n b→ℝ):
    cadVectorEval (farVectorValue (m:=m) (n:=n) (b:=b)) (concatAmbient (concatAmbient y v) (namedPoint (farVectorPack a c w)))=v:=by
  ext i;simp [cadVectorEval,farVectorValue,saEval,concatAmbient]
theorem farVectorEndpoint_eval {m n b:ℕ}(y:Ambient m)(v:Ambient n)(a c:ℝ)(w:FarWitnessSlots n b→ℝ)(i:Fin 2):
    saEval (farVectorEndpoint (m:=m) (n:=n) (b:=b) i) (concatAmbient (concatAmbient y v) (namedPoint (farVectorPack a c w)))=![a,c] i:=by
  simp [farVectorEndpoint,namedCoordinate_eval,farVectorPack]
theorem farVectorOld_eval {m n b:ℕ}(y:Ambient m)(v:Ambient n)(a c:ℝ)(w:FarWitnessSlots n b→ℝ)(i:FarWitnessSlots n b):
    saEval (farVectorOld (m:=m) i) (concatAmbient (concatAmbient y v) (namedPoint (farVectorPack a c w)))=w i:=by
  simp [farVectorOld,namedCoordinate_eval,farVectorPack]

theorem cadFarVectorSubst_eval {m n b:ℕ}(y:Ambient m)(v:Ambient n)(a c:ℝ)(w:FarWitnessSlots n b→ℝ):
    saPolynomialMap (cadFarVectorSubst m n b) (concatAmbient (concatAmbient y v) (namedPoint (farVectorPack a c w)))=
      concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w):=by
  ext i
  induction i using Fin.addCases with
  | right i=>
    simp only [saPolynomialMap,PiLp.toLp_apply,cadFarVectorSubst,Fin.addCases_right,farVectorOld_eval]
    simp [concatAmbient,namedPoint]
  | left i=>
    simp only [saPolynomialMap,PiLp.toLp_apply,cadFarVectorSubst,Fin.addCases_left]
    rw [show concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w) (Fin.castAdd _ i)=cadTuplePoint y ![a,c] i by simp [concatAmbient]]
    induction i using Fin.addCases with
    | left i=>simp [farVectorY,saEval,concatAmbient,cadTuplePoint]
    | right i=>rw [Fin.addCases_right,farVectorEndpoint_eval,cadTuplePoint_suffix]

theorem cadFarVectorSentinelSubst_eval {m n b:ℕ}(y:Ambient m)(v:Ambient n)(a c:ℝ)(w:FarWitnessSlots n b→ℝ)(j:Fin 2):
    saPolynomialMap (cadFarVectorSentinelSubst m n b j) (concatAmbient (concatAmbient y v) (namedPoint (farVectorPack a c w)))=
      concatAmbient y (scalarPoint (![a,c] j)):=by
  ext i
  induction i using Fin.lastCases with
  | last=>
    simp only [saPolynomialMap,PiLp.toLp_apply,cadFarVectorSentinelSubst,Fin.lastCases_last,farVectorEndpoint_eval]
    exact (concatAmbient_last y _).symm
  | cast i=>
    simp only [saPolynomialMap,PiLp.toLp_apply,cadFarVectorSentinelSubst,Fin.lastCases_castSucc]
    simp [farVectorY,saEval,concatAmbient,show i.castSucc=Fin.castAdd 1 i from rfl]

def cadFarVectorFormula {m n b:ℕ}(Aleft Aright:SAExpr (m+1))(G:SAExpr (FarWitnessDim m n b))
    (j:Fin (b+1)):SAExpr (FarVectorDim m n b):=
  .conj (Aleft.subst (cadFarVectorSentinelSubst m n b 0))
    (.conj (Aright.subst (cadFarVectorSentinelSubst m n b 1))
      (.conj (G.subst (cadFarVectorSubst m n b))
        (cadVectorEqualFormula farVectorValue (fun i=>farVectorOld (farBasisSlot (Fin.last b) j i)))))

theorem cadFarVectorFormula_exact {m n b:ℕ}(Aleft Aright:SAExpr (m+1))(G:SAExpr (FarWitnessDim m n b))
    (j:Fin (b+1))(y:Ambient m)(v:Ambient n)(a c:ℝ)(w:FarWitnessSlots n b→ℝ):
    (cadFarVectorFormula Aleft Aright G j).holds (concatAmbient (concatAmbient y v) (namedPoint (farVectorPack a c w)))↔
      Aleft.holds (concatAmbient y (scalarPoint a))∧Aright.holds (concatAmbient y (scalarPoint c))∧
      G.holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))∧v=farBasisRead w (Fin.last b) j:=by
  unfold cadFarVectorFormula
  simp only [SAExpr.holds,SAExpr.subst_holds,cadFarVectorSentinelSubst_eval,cadFarVectorSubst_eval,
    cadVectorEqualFormula_exact,farVectorValue_eval]
  have H:cadVectorEval (fun i=>farVectorOld (m:=m) (farBasisSlot (Fin.last b) j i))
      (concatAmbient (concatAmbient y v) (namedPoint (farVectorPack a c w)))=farBasisRead w (Fin.last b) j:=by
    ext i;simp [cadVectorEval,farVectorOld_eval,farBasisRead]
  rw [H]
  rfl

end
end R604
