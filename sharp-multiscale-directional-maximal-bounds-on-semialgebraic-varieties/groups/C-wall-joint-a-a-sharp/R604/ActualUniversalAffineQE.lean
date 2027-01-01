module
public import R604.ActualUniversalAffineColumnGraph

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def affineParamY {m n:ℕ}(P:Ambient (AffineColumnParameters m n)):Ambient m:=
  WithLp.toLp 2 (fun i=>P (Fin.castAdd 1 (Fin.castAdd n i)))

def affineParamC {m n:ℕ}(P:Ambient (AffineColumnParameters m n)):Ambient n:=
  WithLp.toLp 2 (fun i=>P (Fin.castAdd 1 (Fin.natAdd m i)))

def affineParamQ {m n:ℕ}(P:Ambient (AffineColumnParameters m n)):ℝ:=P (Fin.last (m+n))

theorem affineParamY_exact {m n:ℕ}(y:Ambient m)(c:Ambient n)(q:ℝ):
    affineParamY (cadAffineParameterPoint y c q)=y:=by
  ext i
  simp [affineParamY,cadAffineParameterPoint,concatAmbient]

theorem affineParamC_exact {m n:ℕ}(y:Ambient m)(c:Ambient n)(q:ℝ):
    affineParamC (cadAffineParameterPoint y c q)=c:=by
  ext i
  simp [affineParamC,cadAffineParameterPoint,concatAmbient]

theorem affineParamQ_exact {m n:ℕ}(y:Ambient m)(c:Ambient n)(q:ℝ):
    affineParamQ (cadAffineParameterPoint y c q)=q:=concatAmbient_last _ _

theorem affineParam_surj {m n:ℕ}(P:Ambient (AffineColumnParameters m n)):
    ∃y:Ambient m,∃c:Ambient n,∃q:ℝ,P=cadAffineParameterPoint y c q:=by
  obtain ⟨y,c,h⟩:=cadTuplePoint_surj (n:=m) (k:=n) (parameterBase P)
  refine ⟨y,WithLp.toLp 2 c,P (Fin.last (m+n)),?_⟩
  change P=concatAmbient (cadTuplePoint y c) (scalarPoint (P (Fin.last (m+n))))
  rw [h]
  exact (parameterBase_last_concat P).symm

def cadUniversalAffineBudgetPoly (m n:ℕ):ℕ[X]:=
  (cadExistBlockBudgetPoly (AffineColumnParameters m n+2) n).comp (X+2)

def universalAffineValue {m n:ℕ}(X:Ambient m→ℝ→Ambient n)
    (P:Ambient (AffineColumnParameters m n))(t:ℝ):ℝ:=
  affineParamQ P+∑i:Fin n,affineParamC P i*X (affineParamY P) t i

/-- All affine coefficients are RETAINED variables in this graph;
hence a choice of them depending semialgebraically on other parameters
can be substituted without any increase in the number of variables
depending on the sampling set. -/
theorem actual_universal_affine_column_graph_quantitative {m n D:ℕ}
    (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:Ambient m→ℝ→Ambient n)
    (A:SAExpr ((m+1)+n))(hAS:A.size≤D)(hAD:A.degree≤D)
    (hA:∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
      A.holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V∧t∈S y∧v=X y t):
    SemialgebraicComplexity ((cadUniversalAffineBudgetPoly m n).eval D)
      (parameterizedScalarGraphOn (affineParamY (m:=m) (n:=n) ⁻¹' V)
        (fun P=>S (affineParamY P)) (universalAffineValue X)):=by
  let B:SAExpr ((AffineColumnParameters m n+2)+n):=
    .conj (A.subst (cadUniversalColumnProject m n)) (.eqZero (cadUniversalAffineEquation m n))
  have hBS:B.size≤D+2:=by
    simp only [B,SAExpr.size,SAExpr.subst_size]
    omega
  have hBD:B.degree≤D+2:=by
    simp only [B,SAExpr.degree,max_le_iff]
    refine ⟨?_,(cadUniversalAffineEquation_degree m n).trans (by omega)⟩
    have H:=SAExpr.subst_degree (cadUniversalColumnProject m n) (cadUniversalColumnProject_degree m n) A
    simpa only [Nat.mul_one] using H.trans (Nat.mul_le_mul_right 1 (hAD.trans (by omega)))
  obtain ⟨C,hCS,hCD,hC⟩:=actual_cad_quantitative_block_existential B hBS hBD
  have hBudget:(cadUniversalAffineBudgetPoly m n).eval D=cadExistBlockBudget (AffineColumnParameters m n+2) n (D+2):=by
    simp [cadUniversalAffineBudgetPoly,Polynomial.eval_comp,cadExistBlockBudgetPoly_eval]
  rw [hBudget]
  refine ⟨C,hCS,hCD,?_⟩
  ext x
  obtain ⟨P,v,rfl⟩:=cadTuplePoint_surj (n:=AffineColumnParameters m n) (k:=2) x
  obtain ⟨y,c,q,rfl⟩:=affineParam_surj (m:=m) (n:=n) P
  have hV:v=![v 0,v 1]:=by ext i;fin_cases i <;> rfl
  rw [hV]
  change C.holds _↔_
  rw [hC,parameterizedScalarGraphOn_tuple_exact]
  simp only [mem_preimage,affineParamY_exact,universalAffineValue,affineParamC_exact,affineParamQ_exact]
  have H:∀w:Ambient n,B.holds (concatAmbient (cadTuplePoint (cadAffineParameterPoint y c q) ![v 0,v 1]) w)↔
      y∈V∧v 0∈S y∧w=X y (v 0)∧v 1=q+∑i:Fin n,c i*w i:=by
    intro w
    change (A.subst (cadUniversalColumnProject m n)).holds _∧saEval (cadUniversalAffineEquation m n) _=0↔_
    rw [SAExpr.subst_holds,cadUniversalColumnProject_eval,hA,cadUniversalAffineEquation_eval,sub_eq_zero]
    tauto
  simp_rw [H]
  constructor
  · rintro ⟨w,hy,ht,rfl,hz⟩
    exact ⟨hy,ht,hz⟩
  · rintro ⟨hy,ht,hz⟩
    exact ⟨X y (v 0),hy,ht,rfl,hz⟩

end
end R604
