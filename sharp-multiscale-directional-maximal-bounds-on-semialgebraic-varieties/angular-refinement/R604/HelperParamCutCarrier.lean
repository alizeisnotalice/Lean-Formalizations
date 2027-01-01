module
public import R604.HelperParamJointCut
public import R604.ActualFiniteFiberDimension

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1000000

def paramPrefixExpr {m:ℕ}(k:ℕ)(B:SAExpr m):SAExpr (m+k):=
  B.subst (fun i=>MvPolynomial.X (Fin.castAdd k i))

theorem paramPrefixExpr_exact {m k:ℕ}(B:SAExpr m)(x:Ambient (m+k)):
    (paramPrefixExpr k B).holds x↔B.holds (wallPrefix x):=by
  unfold paramPrefixExpr
  rw [SAExpr.subst_holds]
  have H:saPolynomialMap (fun i:Fin m=>MvPolynomial.X (Fin.castAdd k i)) x=wallPrefix x:=by
    ext i
    simp [saPolynomialMap,saEval,wallPrefix]
  rw [H]

theorem paramPrefixExpr_bound {m k D:ℕ}(B:SAExpr m)(hS:B.size≤D)(hD:B.degree≤D):
    (paramPrefixExpr k B).size≤D∧(paramPrefixExpr k B).degree≤D:=by
  unfold paramPrefixExpr
  exact ⟨by rwa [SAExpr.subst_size],(SAExpr.subst_degree _ (fun i=>show (MvPolynomial.X (Fin.castAdd k i):MvPolynomial (Fin (m+k)) ℝ).totalDegree≤1 by simp) _).trans (by simpa using hD)⟩

theorem paramPrefix_groupGraphPoint {m n s:ℕ}(V:Ambient m→Fin s→Ambient n)(x:Ambient m):
    wallPrefix (groupGraphPoint V x)=x:=by
  ext i
  simp [wallPrefix,groupGraphPoint]

theorem paramPrefix_tuple {m:ℕ}(y:Ambient m)(t:ℝ):wallPrefix (cadTuplePoint y ![t])=y:=by
  ext i
  simp [wallPrefix,cadTuplePoint_base]

theorem actual_param_cut_carrier {m n s D B N:ℕ}{S:Set (Ambient (m+1))}{V:Ambient (m+1)→Fin s→Ambient n}
    (h:GroupCarrier D (m+1) S V)(C:ParamCut m B N):
    GroupCarrier (D+B+1) m (S∩C.expr.denotation) V:=by
  obtain ⟨A,hAS,hAD,hA⟩:=h.1
  obtain ⟨G,hGS,hGD,hG⟩:=h.2.1
  let M:=D+B+1
  have hS:SemialgebraicComplexity M (S∩C.expr.denotation):=by
    refine ⟨.conj A C.expr,?_,?_,?_⟩
    · simp only [SAExpr.size];have hCS:=C.size_le;omega
    · simp only [SAExpr.degree];exact max_le (hAD.trans (by omega)) (C.degree_le.trans (by omega))
    · ext x
      change (A.holds x∧C.expr.holds x)↔_
      change (x∈A.denotation∧x∈C.expr.denotation)↔_
      rw [hA]
      rfl
  have hGraph:SemialgebraicComplexity M (groupGraphPoint V '' (S∩C.expr.denotation)):=by
    let Z:=paramPrefixExpr (s*n) C.expr
    have hZ:=paramPrefixExpr_bound (k:=s*n) C.expr C.size_le C.degree_le
    refine ⟨.conj G Z,?_,?_,?_⟩
    · simp only [SAExpr.size];have H:Z.size≤B:=hZ.1;omega
    · simp only [SAExpr.degree];exact max_le (hGD.trans (by omega)) (hZ.2.trans (by omega))
    · ext x
      change G.holds x∧Z.holds x↔_
      unfold Z
      rw [paramPrefixExpr_exact]
      change x∈G.denotation∧wallPrefix x∈C.expr.denotation↔_
      rw [hG]
      constructor
      · rintro ⟨⟨v,hv,rfl⟩,hvC⟩
        rw [paramPrefix_groupGraphPoint] at hvC
        exact ⟨v,⟨hv,hvC⟩,rfl⟩
      · rintro ⟨v,⟨hv,hvC⟩,rfl⟩
        exact ⟨⟨v,hv,rfl⟩,by rw [paramPrefix_groupGraphPoint];exact hvC⟩
  refine ⟨hS,hGraph,realDimensionLE_of_dimH_le (actual_semialgebraic_finite_fiber_dimH (m:=m) (n:=1) hS ?_)⟩
  intro y
  apply ((C.cuts y).finite_toSet.image (fun t=>cadTuplePoint y ![t])).subset
  intro x hx
  obtain ⟨z,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=1) x
  have hv:v=![v 0]:=by funext i;fin_cases i;rfl
  rw [hv] at hx ⊢
  have hz:z=y:=by have H:=hx.2;rw [paramPrefix_tuple] at H;exact H
  subst z
  refine ⟨v 0,?_,rfl⟩
  exact (C.exact_at y (v 0)).mp hx.1.2

end
end R604
