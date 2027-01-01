module
public import R604.ActualSamplingMarkerRoster

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadNearVectorGraphFormula {m n:ℕ}(B:SAExpr (m+1))(A:SAExpr ((m+1)+n)):SAExpr ((m+n)+1):=
  .conj (B.subst (Fin.lastCases (MvPolynomial.X (Fin.last (m+n)))
    (fun i=>MvPolynomial.X (Fin.castAdd 1 (Fin.castAdd n i)))))
    (A.subst (cadColumnSubst (fun i=>MvPolynomial.X (Fin.castAdd 1 (Fin.castAdd n i)))
      (MvPolynomial.X (Fin.last (m+n))) (fun i=>MvPolynomial.X (Fin.castAdd 1 (Fin.natAdd m i)))))

theorem cadNearVectorGraphFormula_exact {m n:ℕ}(B:SAExpr (m+1))(A:SAExpr ((m+1)+n))
    (y:Ambient m)(v:Ambient n)(e:ℝ):
    (cadNearVectorGraphFormula B A).holds (concatAmbient (concatAmbient y v) (scalarPoint e))↔
      B.holds (concatAmbient y (scalarPoint e))∧A.holds (concatAmbient (cadTuplePoint y ![e]) v):=by
  unfold cadNearVectorGraphFormula
  simp only [SAExpr.holds,SAExpr.subst_holds,cadColumnSubst_eval]
  have hB:saPolynomialMap (Fin.lastCases (MvPolynomial.X (Fin.last (m+n)))
      (fun i=>MvPolynomial.X (Fin.castAdd 1 (Fin.castAdd n i)))) (concatAmbient (concatAmbient y v) (scalarPoint e))=
      concatAmbient y (scalarPoint e):=by
    ext i
    induction i using Fin.lastCases with
    | last=>simp [saPolynomialMap,saEval,concatAmbient_last]
    | cast i=>
      simp only [saPolynomialMap,PiLp.toLp_apply,Fin.lastCases_castSucc]
      simp [saEval,concatAmbient,show i.castSucc=Fin.castAdd 1 i from rfl]
  have hY:cadVectorEval (fun i:Fin m=>MvPolynomial.X (Fin.castAdd 1 (Fin.castAdd n i)))
      (concatAmbient (concatAmbient y v) (scalarPoint e))=y:=by
    ext i;simp [cadVectorEval,saEval,concatAmbient]
  have hV:cadVectorEval (fun i:Fin n=>MvPolynomial.X (Fin.castAdd 1 (Fin.natAdd m i)))
      (concatAmbient (concatAmbient y v) (scalarPoint e))=v:=by
    ext i;simp [cadVectorEval,saEval,concatAmbient]
  rw [hB,hY,hV,show saEval (MvPolynomial.X (Fin.last (m+n))) (concatAmbient (concatAmbient y v) (scalarPoint e))=e from by simp [saEval,concatAmbient_last]]

def cadNearVectorBudgetPoly (m n:ℕ):ℕ[X]:=
  (cadQEBudgetPoly (m+n)).comp (2*Polynomial.X+1)

theorem actual_marker_near_vector_graph {m n E:ℕ}
    (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:Ambient m→ℝ→Ambient n)
    (A:SAExpr ((m+1)+n))(hAS:A.size≤E)(hAD:A.degree≤E)
    (hA:∀y:Ambient m,∀t:ℝ,∀v:Ambient n,A.holds (concatAmbient (cadTuplePoint y ![t]) v)↔
      y∈V∧t∈S y∧v=X y t)
    (B:SAExpr (m+1))(hBS:B.size≤E)(hBD:B.degree≤E)(hB:lastCoordinateGraph B.denotation):
    ∃G:SAExpr (m+n),cadVectorFiberGraph (n:=m) (m:=n) G∧
      G.size≤(cadNearVectorBudgetPoly m n).eval E∧G.degree≤(cadNearVectorBudgetPoly m n).eval E∧
      ∀y:Ambient m,∀v:Ambient n,G.holds (concatAmbient y v)↔
        ∃e:ℝ,B.holds (concatAmbient y (scalarPoint e))∧y∈V∧e∈S y∧v=X y e:=by
  let F:=cadNearVectorGraphFormula B A
  let P:Fin (m+1)→MvPolynomial (Fin (m+n+1)) ℝ:=Fin.lastCases (MvPolynomial.X (Fin.last (m+n)))
     (fun i=>MvPolynomial.X (Fin.castAdd 1 (Fin.castAdd n i)))
  have hD1:∀i,(P i).totalDegree≤1:=by
    intro i;induction i using Fin.lastCases <;> simp [P]
  have hD2:=cadColumnSubst_degree (L:=1) (fun i:Fin m=>MvPolynomial.X (Fin.castAdd 1 (Fin.castAdd n i)))
    (MvPolynomial.X (Fin.last (m+n))) (fun i:Fin n=>MvPolynomial.X (Fin.castAdd 1 (Fin.natAdd m i)))
    (by intro i;simp) (by simp) (by intro i;simp)
  have hS:F.size≤2*E+1:=by unfold F cadNearVectorGraphFormula;simp only [SAExpr.size,SAExpr.subst_size];omega
  have hD:F.degree≤2*E+1:=by
    unfold F cadNearVectorGraphFormula
    simp only [SAExpr.degree,max_le_iff]
    have H1:=SAExpr.subst_degree _ hD1 B
    have H2:=SAExpr.subst_degree _ hD2 A
    simp only [Nat.mul_one] at H1 H2
    exact ⟨H1.trans (hBD.trans (by omega)),H2.trans (hAD.trans (by omega))⟩
  obtain ⟨G,hGS,hGD,hG⟩:=actual_cad_quantitative_existential F hS hD
  have hE:(cadNearVectorBudgetPoly m n).eval E=cadQEBudget (m+n) (2*E+1):=by
    simp [cadNearVectorBudgetPoly,Polynomial.eval_comp,cadQEBudgetPoly_eval]
  have hExact:∀y:Ambient m,∀v:Ambient n,G.holds (concatAmbient y v)↔
      ∃e:ℝ,B.holds (concatAmbient y (scalarPoint e))∧y∈V∧e∈S y∧v=X y e:=by
    intro y v
    rw [hG]
    simp only [F,cadNearVectorGraphFormula_exact,hA]
  refine ⟨G,?_,by rwa [hE],by rwa [hE],hExact⟩
  intro y u v hu hv
  obtain ⟨e,he,hy,heS,rfl⟩:=(hExact y u).mp hu
  obtain ⟨f,hf,hy',hfS,rfl⟩:=(hExact y v).mp hv
  have H:=hB _ he _ hf (fun i=>by simp [concatAmbient,show i.castSucc=Fin.castAdd 1 i from rfl])
  have H':=congrArg (fun z:Ambient (m+1)=>z (Fin.last m)) H
  have hEq:e=f:=by simpa [concatAmbient_last] using H'
  rw [hEq]

end
end R604
