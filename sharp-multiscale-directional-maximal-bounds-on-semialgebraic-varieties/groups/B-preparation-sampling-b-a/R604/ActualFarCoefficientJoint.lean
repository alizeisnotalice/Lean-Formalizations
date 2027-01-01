module
public import R604.PublicPaperVocabulary
public import R604.ActualFarCoefficientFormula

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1500000

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadFarCoefficientBudgetPoly

theorem cadFarCoefficientFormula_bound {m n b E:ℕ}(G:SAExpr (FarWitnessDim m n b))(A0:SAExpr ((m+1)+n))
    (hGS:G.size≤(cadFarMarkerJointBudgetPoly m n b).eval E)
    (hGD:G.degree≤(cadFarMarkerJointBudgetPoly m n b).eval E)(hAS:A0.size≤E)(hAD:A0.degree≤E):
    (cadFarCoefficientFormula G A0).size≤(cadFarCoefficientBudgetPoly m n b).eval E∧
    (cadFarCoefficientFormula G A0).degree≤(cadFarCoefficientBudgetPoly m n b).eval E:=by
  have hG:=(SAExpr.subst_degree _ (cadFarCoeffOldSubst_degree m n b) G).trans (by simpa using hGD)
  have hX:=cadColumnSubst_degree (L:=1) (farCoeffBaseY (m:=m) (n:=n) (b:=b)) farCoeffBaseT farCoeffNamedX
    (by intro i;simp [farCoeffBaseY]) (by simp [farCoeffBaseT]) (fun i=>namedCoordinate_degree _)
  have hA:=(SAExpr.subst_degree _ hX A0).trans (by simpa using hAD)
  have hU:=SAExpr.fixedAll_bound (D:=1+2*n) (fun j:Fin (b+1)=>cadVectorEqualFormula (farCoeffNamedU (m:=m) (n:=n) j) (farCoeffNamedOldU (m:=m) (n:=n) j)) (by
    intro j
    have H:=cadVectorEqualFormula_bound (farCoeffNamedU (m:=m) (n:=n) j) (farCoeffNamedOldU (m:=m) (n:=n) j)
      (L:=1) (fun i=>namedCoordinate_degree _) (fun i=>namedCoordinate_degree _)
    exact ⟨H.1,H.2.trans (by omega)⟩)
  have hC:=cadLinearRepresentationFormula_bound (farCoeffNamedX (m:=m) (n:=n) (b:=b)) farCoeffNamedU farCoeffNamedA
    (fun i=>(namedCoordinate_degree _).trans (by decide)) (fun j i=>namedCoordinate_degree _) (fun j=>namedCoordinate_degree _)
  simp only [Fintype.card_fin] at hU
  simp only [cadFarCoefficientFormula,SAExpr.size,SAExpr.degree,SAExpr.subst_size,max_le_iff,
    cadFarCoefficientBudgetPoly,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith [hU.1,hU.2,hC.1,hC.2]

/-- Given a chosen single-valued joint far witness graph, the
actual basis and every coefficient are jointly semialgebraic
through the literal unique linear solution; no integral is used
as an extra definability assumption. -/
theorem far_coefficient_joint_unique {m n b:ℕ}{a c:ℝ}(D:FiberChainData n a c)
    (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:Ambient m→ℝ→Ambient n)
    (A0:SAExpr ((m+1)+n))
    (hA:∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
      A0.holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V∧t∈S y∧v=X y t)
    (y:Ambient m)(hy:y∈V)(hDom:Ioo a c⊆S y)(hX:∀t∈Ioo a c,X y t=D.X 0 t)
    (G:SAExpr (FarWitnessDim m n b))(hG:cadVectorFiberGraph (n:=m+2) (m:=Fintype.card (FarWitnessSlots n b)) G)
    (w:FarWitnessSlots n b→ℝ)(hw:G.holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w)))
    (P:FarBasisPacket D 0 (b+1))(hPU:P.U=farBasisRead w (Fin.last b)):
    ∀t∈Ioo a c,∃v:FarCoefficientSlots n b→ℝ,
      (cadFarCoefficientFormula G A0).holds (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint v))∧
      (∀u:FarCoefficientSlots n b→ℝ,(cadFarCoefficientFormula G A0).holds
        (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint u))→u=v)∧
      farCoeffOld v=w∧markerReadX (farCoeffLinear v)=D.X 0 t∧
      markerReadU (farCoeffLinear v)=P.U∧markerReadA (farCoeffLinear v)=(fun i=>P.A i t):=by
  intro t ht
  let v:=farCoeffPack w (markerLinearPack (D.X 0 t) P.U (fun i=>P.A i t))
  have hO:farCoeffOld v=w:=farCoeffPack_old _ _
  have hL:farCoeffLinear v=markerLinearPack (D.X 0 t) P.U (fun i=>P.A i t):=farCoeffPack_linear _ _
  have hXv:markerReadX (farCoeffLinear v)=D.X 0 t:=by rw [hL,markerLinearPack_X]
  have hUv:markerReadU (farCoeffLinear v)=P.U:=by rw [hL,markerLinearPack_U]
  have hAv:markerReadA (farCoeffLinear v)=(fun i=>P.A i t):=by rw [hL,markerLinearPack_A]
  have hv:(cadFarCoefficientFormula G A0).holds (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint v)):=by
    apply (cadFarCoefficientFormula_exact G A0 y a c t v).mpr
    rw [hO,hXv,hUv,hAv]
    exact ⟨hw,(hA y t _).mpr ⟨hy,hDom ht,(hX t ht).symm⟩,fun i=>congrFun hPU i,P.expansion t ht⟩
  refine ⟨v,hv,?_,hO,hXv,hUv,hAv⟩
  intro u hu
  have H:=(cadFarCoefficientFormula_exact G A0 y a c t u).mp hu
  have hOld:farCoeffOld u=w:=by
    have hEq:=hG (cadTuplePoint y ![a,c]) _ _ H.1 hw
    funext i
    have H:=congrArg (fun z=>namedRead z i) hEq
    simpa [namedRead_point] using H
  have hXu:markerReadX (farCoeffLinear u)=D.X 0 t:=((hA y t _).mp H.2.1).2.2.trans (hX t ht)
  have hUu:markerReadU (farCoeffLinear u)=P.U:=funext fun i=>(H.2.2.1 i).trans (by rw [hOld,←hPU])
  have hAu:markerReadA (farCoeffLinear u)=(fun i=>P.A i t):=farBasisLinearMap_injective P.independent (by
    change (∑i,markerReadA (farCoeffLinear u) i • P.U i)=∑i,P.A i t • P.U i
    have H':=H.2.2.2
    rw [hXu,hUu] at H'
    exact H'.symm.trans (P.expansion t ht))
  have hLin:farCoeffLinear u=farCoeffLinear v:=by
    rw [←markerLinearPack_eta (farCoeffLinear u),hXu,hUu,hAu,hL]
  funext i
  rcases i with i|i
  · exact congrFun (hOld.trans hO.symm) i
  · exact congrFun hLin i

end
end R604
