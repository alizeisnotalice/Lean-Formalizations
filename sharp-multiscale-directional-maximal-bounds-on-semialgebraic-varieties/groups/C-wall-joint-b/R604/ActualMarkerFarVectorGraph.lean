module
public import R604.ActualMarkerFarVectorFormula

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem farVectorPack_surj {n b:ℕ}(p:Ambient (Fintype.card (FarVectorSlots n b))):
    ∃a c:ℝ,∃w:FarWitnessSlots n b→ℝ,p=namedPoint (farVectorPack a c w):=by
  let f:=namedRead p
  refine ⟨f (.inl 0),f (.inl 1),fun i=>f (.inr i),?_⟩
  have H:f=farVectorPack (f (.inl 0)) (f (.inl 1)) (fun i=>f (.inr i)):=by
    funext i
    rcases i with i|i
    · fin_cases i <;> rfl
    · rfl
  rw [←H]
  exact (namedPoint_read p).symm

theorem markerScalarGraph_value_unique {m:ℕ}{B:SAExpr (m+1)}(hB:lastCoordinateGraph B.denotation)
    (y:Ambient m){t u:ℝ}(ht:B.holds (concatAmbient y (scalarPoint t)))
    (hu:B.holds (concatAmbient y (scalarPoint u))):t=u:=by
  have H:=hB _ ht _ hu (fun i=>by simp [concatAmbient,show i.castSucc=Fin.castAdd 1 i from rfl])
  have H':=congrArg (fun z:Ambient (m+1)=>z (Fin.last m)) H
  simpa [concatAmbient_last] using H'

def cadFarVectorBudgetPoly (m n b:ℕ):ℕ[X]:=
  (cadExistBlockBudgetPoly (m+n) (Fintype.card (FarVectorSlots n b))).comp (3*Polynomial.X+Polynomial.C (5+2*n))

theorem actual_marker_far_vector_graph {m n b E:ℕ}
    (Aleft Aright:SAExpr (m+1))(G:SAExpr (FarWitnessDim m n b))(j:Fin (b+1))
    (hLeft:lastCoordinateGraph Aleft.denotation)(hRight:lastCoordinateGraph Aright.denotation)
    (hG:cadVectorFiberGraph (n:=m+2) (m:=Fintype.card (FarWitnessSlots n b)) G)
    (hLS:Aleft.size≤E)(hLD:Aleft.degree≤E)(hRS:Aright.size≤E)(hRD:Aright.degree≤E)(hGS:G.size≤E)(hGD:G.degree≤E):
    ∃B:SAExpr (m+n),cadVectorFiberGraph (n:=m) (m:=n) B∧
      B.size≤(cadFarVectorBudgetPoly m n b).eval E∧B.degree≤(cadFarVectorBudgetPoly m n b).eval E∧
      ∀y:Ambient m,∀v:Ambient n,B.holds (concatAmbient y v)↔
        ∃a c:ℝ,∃w:FarWitnessSlots n b→ℝ,
          Aleft.holds (concatAmbient y (scalarPoint a))∧Aright.holds (concatAmbient y (scalarPoint c))∧
          G.holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))∧v=farBasisRead w (Fin.last b) j:=by
  let F:=cadFarVectorFormula Aleft Aright G j
  have hSent:∀k:Fin 2,∀i:Fin (m+1),(cadFarVectorSentinelSubst m n b k i).totalDegree≤1:=by
    intro k i
    induction i using Fin.lastCases with
    | last=>simpa [cadFarVectorSentinelSubst,farVectorEndpoint] using (namedCoordinate_degree (m:=m+n) (.inl k:FarVectorSlots n b))
    | cast i=>simp [cadFarVectorSentinelSubst,farVectorY]
  have hSub:∀i:Fin (FarWitnessDim m n b),(cadFarVectorSubst m n b i).totalDegree≤1:=by
    intro i
    induction i using Fin.addCases with
    | right i=>simpa [cadFarVectorSubst,farVectorOld] using (namedCoordinate_degree (m:=m+n) (.inr ((Fintype.equivFin (FarWitnessSlots n b)).symm i):FarVectorSlots n b))
    | left i=>
      induction i using Fin.addCases with
      | left i=>simp [cadFarVectorSubst,farVectorY]
      | right i=>simpa [cadFarVectorSubst,farVectorEndpoint] using (namedCoordinate_degree (m:=m+n) (.inl i:FarVectorSlots n b))
  have hVec:=cadVectorEqualFormula_bound (farVectorValue (m:=m) (n:=n) (b:=b)) (fun i=>farVectorOld (farBasisSlot (Fin.last b) j i))
    (L:=1) (by intro i;simp [farVectorValue]) (fun i=>namedCoordinate_degree _)
  have hFS:F.size≤3*E+5+2*n:=by
    unfold F cadFarVectorFormula
    simp only [SAExpr.size,SAExpr.subst_size]
    omega
  have hFD:F.degree≤3*E+5+2*n:=by
    have H1:=SAExpr.subst_degree _ (hSent 0) Aleft
    have H2:=SAExpr.subst_degree _ (hSent 1) Aright
    have H3:=SAExpr.subst_degree _ hSub G
    simp only [Nat.mul_one] at H1 H2 H3
    unfold F cadFarVectorFormula
    simp only [SAExpr.degree,max_le_iff]
    exact ⟨by omega,by omega,by omega,by omega⟩
  obtain ⟨B,hBS,hBD,hB⟩:=actual_cad_quantitative_block_existential F hFS hFD
  have hE:(cadFarVectorBudgetPoly m n b).eval E=cadExistBlockBudget (m+n) (Fintype.card (FarVectorSlots n b)) (3*E+5+2*n):=by
    simp [cadFarVectorBudgetPoly,Polynomial.eval_comp,cadExistBlockBudgetPoly_eval,add_assoc]
  have hExact:∀y:Ambient m,∀v:Ambient n,B.holds (concatAmbient y v)↔
      ∃a c:ℝ,∃w:FarWitnessSlots n b→ℝ,
        Aleft.holds (concatAmbient y (scalarPoint a))∧Aright.holds (concatAmbient y (scalarPoint c))∧
        G.holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))∧v=farBasisRead w (Fin.last b) j:=by
    intro y v
    rw [hB]
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨a,c,w,rfl⟩:=farVectorPack_surj p
      exact ⟨a,c,w,(cadFarVectorFormula_exact Aleft Aright G j y v a c w).mp hp⟩
    · rintro ⟨a,c,w,h⟩
      exact ⟨namedPoint (farVectorPack a c w),(cadFarVectorFormula_exact Aleft Aright G j y v a c w).mpr h⟩
  refine ⟨B,?_,by rwa [hE],by rwa [hE],hExact⟩
  intro y u v hu hv
  obtain ⟨a,c,w,ha,hc,hw,rfl⟩:=(hExact y u).mp hu
  obtain ⟨a',c',w',ha',hc',hw',rfl⟩:=(hExact y v).mp hv
  have haEq:=markerScalarGraph_value_unique hLeft y ha ha'
  have hcEq:=markerScalarGraph_value_unique hRight y hc hc'
  subst a'
  subst c'
  have hEq:=hG (cadTuplePoint y ![a,c]) _ _ hw hw'
  have hW:w=w':=by
    funext i
    exact (namedRead_point w i).symm.trans ((congrArg (fun z=>namedRead z i) hEq).trans (namedRead_point w' i))
  rw [hW]

end
end R604
