module
public import R604.ActualCurveScalarAlgebra
public import R604.ActualFiberDerivativeOpenDomain
public import R604.ActualUniformBooleanCut

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def ParamScalarFormula {k:ℕ}(S:Set (Ambient k))(f:Ambient k→ℝ)(A:SAExpr (k+1)):Prop:=
  ∀x z,A.holds (cadTuplePoint x ![z])↔x∈S∧z=f x

theorem paramTuple_one {k:ℕ}(x:Ambient k)(u:ℝ):cadTuplePoint x ![u]=concatAmbient x (scalarPoint u):=by
  unfold cadTuplePoint
  congr 1
  ext i
  fin_cases i
  rfl

theorem paramTuple_two {k:ℕ}(x:Ambient k)(u v:ℝ):cadTuplePoint x ![u,v]=concatAmbient x (scalarGraphPoint u v):=cadTuplePoint_scalarGraph x u v

theorem paramTuple_ratio_concat {k:ℕ}(x:Ambient k)(w:ℝ)(z:Ambient 2):
    concatAmbient (cadTuplePoint x ![w]) z=cadTuplePoint x ![w,z 0,z 1]:=by
  have hz:z=concatAmbient (scalarPoint (z 0)) (scalarPoint (z 1)):=by ext i;fin_cases i <;> rfl
  conv_lhs=>rw [hz]
  rw [←concatAmbient_assoc_last,cadTuplePoint_append,cadTuplePoint_append]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem paramTuple_pair_concat {k:ℕ}(x:Ambient k)(z:Ambient 2):
    concatAmbient x z=cadTuplePoint x ![z 0,z 1]:=by
  unfold cadTuplePoint
  congr 1
  ext i
  fin_cases i <;> rfl

def paramScalarRatioRaw {k:ℕ}(A B:SAExpr (k+1))(σ:ℝ):SAExpr (k+3):=
  .conj (A.subst (cadTupleSelect (n:=k) (k:=3) ![1]))
    (.conj (B.subst (cadTupleSelect (n:=k) (k:=3) ![2]))
      (.eqZero (cadTupleVar (n:=k) (k:=3) 0*(MvPolynomial.C σ*cadTupleVar 2)-cadTupleVar 1)))

theorem paramScalarRatioRaw_exact {k:ℕ}(A B:SAExpr (k+1))(σ:ℝ)(x:Ambient k)(w u v:ℝ):
    (paramScalarRatioRaw A B σ).holds (cadTuplePoint x ![w,u,v])↔
      A.holds (cadTuplePoint x ![u])∧B.holds (cadTuplePoint x ![v])∧w*(σ*v)=u:=by
  simp only [paramScalarRatioRaw,SAExpr.holds,cadTupleSelectExpr_exact]
  have h1:(![w,u,v]:Fin 3→ℝ)∘(![1]:Fin 1→Fin 3)=![u]:=by funext i;fin_cases i;rfl
  have h2:(![w,u,v]:Fin 3→ℝ)∘(![2]:Fin 1→Fin 3)=![v]:=by funext i;fin_cases i;rfl
  rw [h1,h2]
  have H:saEval (cadTupleVar (n:=k) (k:=3) 0*(MvPolynomial.C σ*cadTupleVar 2)-cadTupleVar 1)
      (cadTuplePoint x ![w,u,v])=w*(σ*v)-u:=by
    simp [saEval,cadTupleVar,cadTuplePoint_suffix]
  change _∧_∧saEval (cadTupleVar (n:=k) (k:=3) 0*(MvPolynomial.C σ*cadTupleVar 2)-cadTupleVar 1) (cadTuplePoint x ![w,u,v])=0 ↔ _
  rw [H,sub_eq_zero]

theorem paramScalarRatioRaw_bound {k D:ℕ}(A B:SAExpr (k+1))(σ:ℝ)
    (hAS:A.size≤D)(hAD:A.degree≤D)(hBS:B.size≤D)(hBD:B.degree≤D):
    (paramScalarRatioRaw A B σ).size≤2*D+4∧(paramScalarRatioRaw A B σ).degree≤2*D+4:=by
  have h1:(A.subst (cadTupleSelect (n:=k) (k:=3) ![1])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree ![1]) _).trans (by simpa using hAD)
  have h2:(B.subst (cadTupleSelect (n:=k) (k:=3) ![2])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree ![2]) _).trans (by simpa using hBD)
  have h3:(cadTupleVar (n:=k) (k:=3) 0*(MvPolynomial.C σ*cadTupleVar 2)-cadTupleVar 1).totalDegree≤2:=by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      have H: (MvPolynomial.C σ*cadTupleVar (n:=k) (k:=3) 2).totalDegree≤1:=
        (MvPolynomial.totalDegree_mul _ _).trans (by simp [cadTupleVar])
      have H':(cadTupleVar (n:=k) (k:=3) 0).totalDegree≤1:=cadTupleVar_degree _
      omega
    · exact (cadTupleVar_degree _).trans (by decide)
  unfold paramScalarRatioRaw
  simp only [SAExpr.size,SAExpr.degree,SAExpr.subst_size]
  exact ⟨by omega,max_le (h1.trans (by omega)) (max_le (h2.trans (by omega)) (h3.trans (by omega)))⟩

theorem actual_param_scalar_ratio_formula {k D:ℕ}{S:Set (Ambient k)}{f g:Ambient k→ℝ}
    (A B:SAExpr (k+1))(σ:ℝ)(hσ:σ≠0)(hNZ:∀x∈S,g x≠0)
    (hAS:A.size≤D)(hAD:A.degree≤D)(hBS:B.size≤D)(hBD:B.degree≤D)
    (hA:ParamScalarFormula S f A)(hB:ParamScalarFormula S g B):
    ∃C:SAExpr (k+1),C.size≤cadExistBlockBudget (k+1) 2 (2*D+4)∧C.degree≤cadExistBlockBudget (k+1) 2 (2*D+4)∧
      ParamScalarFormula S (fun x=>f x/(σ*g x)) C:=by
  have hBound:=paramScalarRatioRaw_bound A B σ hAS hAD hBS hBD
  obtain ⟨C,hCS,hCD,hC⟩:=actual_cad_quantitative_block_existential (n:=k+1) (m:=2) (paramScalarRatioRaw A B σ) hBound.1 hBound.2
  refine ⟨C,hCS,hCD,fun x w=>?_⟩
  rw [hC]
  simp_rw [paramTuple_ratio_concat,paramScalarRatioRaw_exact,show ∀u,A.holds (cadTuplePoint x ![u])↔x∈S∧u=f x from hA x,show ∀v,B.holds (cadTuplePoint x ![v])↔x∈S∧v=g x from hB x]
  constructor
  · rintro ⟨z,⟨hx,hu⟩,⟨_,hv⟩,hEq⟩
    refine ⟨hx,(eq_div_iff (mul_ne_zero hσ (hNZ x hx))).mpr ?_⟩
    simpa [hu,hv] using hEq
  · rintro ⟨hx,rfl⟩
    exact ⟨scalarGraphPoint (f x) (g x),⟨hx,rfl⟩,⟨hx,rfl⟩,div_mul_cancel₀ _ (mul_ne_zero hσ (hNZ x hx))⟩

end
end R604
