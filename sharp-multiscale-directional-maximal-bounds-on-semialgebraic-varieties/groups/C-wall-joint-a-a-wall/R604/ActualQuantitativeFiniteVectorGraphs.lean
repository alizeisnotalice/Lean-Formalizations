module
public import R604.ActualQuantitativeFiniteFiberGraphs

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def cadVectorFiberGraph {n m:ℕ}(A:SAExpr (n+m)):Prop:=
  ∀y:Ambient n,∀u v:Ambient m,A.holds (concatAmbient y u)→A.holds (concatAmbient y v)→u=v

def cadVectorGraphBudgetPoly (n:ℕ):ℕ→ℕ[X]
  | 0=>X+1
  | m+1=>
    let P:=(cadVectorGraphBudgetPoly n m).comp (cadQEBudgetPoly (n+m))
    let Q:=cadFiniteFiberGraphBudgetPoly (n+m)
    P*Q+P+Q+1

/-- Polynomially many joint single-valued vector graphs covering any
finite fibers of a fixed-dimensional Boolean polynomial relation. -/
theorem actual_quantitative_finite_vector_graphs (n m D:ℕ)(a:SAExpr (n+m))(hS:a.size≤D)(hD:a.degree≤D):
    ∃L:Finset (SAExpr (n+m)),L.card≤(cadVectorGraphBudgetPoly n m).eval D∧
      (∀A∈L,cadVectorFiberGraph (n:=n) (m:=m) A∧A.denotation⊆a.denotation∧
        A.size≤(cadVectorGraphBudgetPoly n m).eval D∧A.degree≤(cadVectorGraphBudgetPoly n m).eval D)∧
      ∀y:Ambient n,Set.Finite {v:Ambient m|a.holds (concatAmbient y v)}→
        ∀v:Ambient m,a.holds (concatAmbient y v)→∃A∈L,A.holds (concatAmbient y v):=by
  induction m generalizing D with
  | zero=>
    refine ⟨{a},by simp [cadVectorGraphBudgetPoly],?_,?_⟩
    · intro A hA
      have h:A=a:=Finset.mem_singleton.mp hA
      subst A
      refine ⟨fun y u v hu hv=>Subsingleton.elim _ _,subset_rfl,?_,?_⟩
      · simpa [cadVectorGraphBudgetPoly] using hS.trans (Nat.le_succ D)
      · simpa [cadVectorGraphBudgetPoly] using hD.trans (Nat.le_succ D)
    · exact fun y _ v hv=>⟨a,Finset.mem_singleton_self _,hv⟩
  | succ m ih=>
    obtain ⟨b,hBS,hBD,hB⟩:=actual_cad_quantitative_existential a hS hD
    obtain ⟨I,hI,hIP,hIC⟩:=ih (cadQEBudget (n+m) D) b hBS hBD
    obtain ⟨J,hJ,hJP,hJC⟩:=actual_quantitative_finite_fiber_root_graphs a hS hD
    let P:=(cadVectorGraphBudgetPoly n m).eval (cadQEBudget (n+m) D)
    let Q:=(cadFiniteFiberGraphBudgetPoly (n+m)).eval D
    let L:Finset (SAExpr (n+(m+1))):=(I.product J).image (fun ij=>.conj (cadLiftBaseExpr ij.1) ij.2)
    have hBudget:(cadVectorGraphBudgetPoly n (m+1)).eval D=P*Q+P+Q+1:=by
      simp [cadVectorGraphBudgetPoly,Polynomial.eval_comp,cadQEBudgetPoly_eval,P,Q]
    have hC:∀A:SAExpr (n+m),∀B:SAExpr ((n+m)+1),∀y:Ambient n,∀v:Ambient m,∀t:ℝ,
      (SAExpr.conj (cadLiftBaseExpr A) B).holds (concatAmbient y (concatAmbient v (scalarPoint t)))↔
      A.holds (concatAmbient y v)∧B.holds (concatAmbient (concatAmbient y v) (scalarPoint t)):=by
      intro A B y v t
      rw [←concatAmbient_assoc_last]
      simp [SAExpr.holds,cadLiftBaseExpr_holds,cadParameterBase_concat]
    refine ⟨L,?_,?_,?_⟩
    · rw [hBudget]
      calc
        L.card≤(I.product J).card:=Finset.card_image_le
        _=I.card*J.card:=Finset.card_product _ _
        _≤P*Q:=Nat.mul_le_mul hI hJ
        _≤_:=by omega
    · intro G hG
      obtain ⟨⟨A,B⟩,hAB,rfl⟩:=Finset.mem_image.mp hG
      obtain ⟨hA,hB'⟩:=Finset.mem_product.mp hAB
      have HA:=hIP A hA
      have HB:=hJP B hB'
      refine ⟨?_,?_,?_,?_⟩
      · intro y u v hu hv
        rw [←parameterBase_last_concat u] at hu
        rw [←parameterBase_last_concat v] at hv
        rw [hC] at hu hv
        have hEq:parameterBase u=parameterBase v:=HA.1 y _ _ hu.1 hv.1
        have ht:u (Fin.last m)=v (Fin.last m):=by
          have HH:=HB.1
          rw [hEq] at hu
          have hXY:=HH _ hu.2 _ hv.2 (fun i=>by simp [concatAmbient,show i.castSucc=Fin.castAdd 1 i from rfl])
          have H:=congrArg (fun z:Ambient (n+m+1)=>z (Fin.last (n+m))) hXY
          simpa [concatAmbient_last] using H
        rw [←parameterBase_last_concat u,←parameterBase_last_concat v,hEq,ht]
      · intro x hx
        exact HB.2.1 hx.2
      · rw [hBudget]
        simp only [SAExpr.size,cadLiftBaseExpr_size]
        dsimp [P,Q] at *
        omega
      · rw [hBudget]
        simp only [SAExpr.degree,max_le_iff]
        refine ⟨(cadLiftBaseExpr_degree A).trans (HA.2.2.2.trans ?_),HB.2.2.2.trans ?_⟩
        all_goals (dsimp [P,Q];omega)
    · intro y hFin v hv
      have hProj:Set.Finite {u:Ambient m|b.holds (concatAmbient y u)}:=by
        apply (hFin.image parameterBase).subset
        intro u hu
        obtain ⟨t,ht⟩:=(hB (concatAmbient y u)).mp hu
        refine ⟨concatAmbient u (scalarPoint t),?_,cadParameterBase_concat _ _⟩
        change a.holds (concatAmbient y (concatAmbient u (scalarPoint t)))
        rw [←concatAmbient_assoc_last]
        exact ht
      let u:=parameterBase v
      let t:=v (Fin.last m)
      have he:v=concatAmbient u (scalarPoint t):=(parameterBase_last_concat v).symm
      rw [he,←concatAmbient_assoc_last] at hv
      obtain ⟨A,hA,hAu⟩:=hIC y hProj u ((hB (concatAmbient y u)).mpr ⟨t,hv⟩)
      have hLast:Set.Finite {s:ℝ|a.holds (concatAmbient (concatAmbient y u) (scalarPoint s))}:=by
        apply (hFin.image (fun w:Ambient (m+1)=>w (Fin.last m))).subset
        intro s hs
        refine ⟨concatAmbient u (scalarPoint s),?_,concatAmbient_last _ _⟩
        change a.holds (concatAmbient y (concatAmbient u (scalarPoint s)))
        rw [←concatAmbient_assoc_last]
        exact hs
      obtain ⟨B,hBB,hBt⟩:=hJC (concatAmbient y u) hLast t hv
      refine ⟨.conj (cadLiftBaseExpr A) B,Finset.mem_image.mpr ⟨(A,B),Finset.mem_product.mpr ⟨hA,hBB⟩,rfl⟩,?_⟩
      rw [he,hC]
      exact ⟨hAu,hBt⟩

end
end R604
