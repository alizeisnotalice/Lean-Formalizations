module
public import R604.ActualCurveScalarFormula

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

def curveScalarRatioRaw (A B:SAExpr 2)(σ:ℝ):SAExpr 4:=
  .conj (A.subst (cadTupleSelect (n:=1) (k:=3) ![1]))
    (.conj (B.subst (cadTupleSelect (n:=1) (k:=3) ![2]))
      (.eqZero (cadTupleVar (n:=1) (k:=3) 0*(MvPolynomial.C σ*cadTupleVar 2)-cadTupleVar 1)))

theorem curveScalarRatioRaw_exact (A B:SAExpr 2)(σ t w u v:ℝ):
    (curveScalarRatioRaw A B σ).holds (cadTuplePoint (scalarPoint t) ![w,u,v])↔
      A.holds (scalarGraphPoint t u)∧B.holds (scalarGraphPoint t v)∧w*(σ*v)=u:=by
  simp only [curveScalarRatioRaw,SAExpr.holds,cadTupleSelectExpr_exact]
  have h1:(![w,u,v]:Fin 3→ℝ)∘(![1]:Fin 1→Fin 3)=![u]:=by funext i;fin_cases i;rfl
  have h2:(![w,u,v]:Fin 3→ℝ)∘(![2]:Fin 1→Fin 3)=![v]:=by funext i;fin_cases i;rfl
  rw [h1,h2]
  have h3:∀z:ℝ,cadTuplePoint (scalarPoint t) ![z]=scalarGraphPoint t z:=by
    intro z;ext i;fin_cases i <;> rfl
  rw [h3,h3]
  have H:saEval (cadTupleVar (n:=1) (k:=3) 0*(MvPolynomial.C σ*cadTupleVar 2)-cadTupleVar 1)
      (cadTuplePoint (scalarPoint t) ![w,u,v])=w*(σ*v)-u:=by
    simp [saEval,cadTupleVar]
    rfl
  change _∧_∧saEval (cadTupleVar (n:=1) (k:=3) 0*(MvPolynomial.C σ*cadTupleVar 2)-cadTupleVar 1) (cadTuplePoint (scalarPoint t) ![w,u,v])=0 ↔ _
  rw [H,sub_eq_zero]

theorem curveScalarRatioRaw_bound {D:ℕ}(A B:SAExpr 2)(σ:ℝ)
    (hAS:A.size≤D)(hAD:A.degree≤D)(hBS:B.size≤D)(hBD:B.degree≤D):
    (curveScalarRatioRaw A B σ).size≤2*D+4∧(curveScalarRatioRaw A B σ).degree≤2*D+4:=by
  have h1:(A.subst (cadTupleSelect (n:=1) (k:=3) ![1])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree ![1]) _).trans (by simpa using hAD)
  have h2:(B.subst (cadTupleSelect (n:=1) (k:=3) ![2])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree ![2]) _).trans (by simpa using hBD)
  have h3:(cadTupleVar (n:=1) (k:=3) 0*(MvPolynomial.C σ*cadTupleVar 2)-cadTupleVar 1).totalDegree≤2:=by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      have H: (MvPolynomial.C σ*cadTupleVar (n:=1) (k:=3) 2).totalDegree≤1:=
        (MvPolynomial.totalDegree_mul _ _).trans (by simp [cadTupleVar])
      have H':(cadTupleVar (n:=1) (k:=3) 0).totalDegree≤1:=cadTupleVar_degree _
      omega
    · exact (cadTupleVar_degree _).trans (by decide)
  unfold curveScalarRatioRaw
  simp only [SAExpr.size,SAExpr.degree,SAExpr.subst_size]
  exact ⟨by omega,max_le (h1.trans (by omega)) (max_le (h2.trans (by omega)) (h3.trans (by omega)))⟩

/-- Literal division by a signed nonzero coordinate, with actual graph
elimination. sigma=1 is the initial signed normalization; a fixed
sigma is +1 or -1 supplies absolute derivative weight later. -/
theorem actual_curve_scalar_ratio_formula {S:Set ℝ}{f g:ℝ→ℝ}{D:ℕ}
    (A B:SAExpr 2)(σ:ℝ)(hσ:σ≠0)(hNZ:∀t∈S,g t≠0)
    (hAS:A.size≤D)(hAD:A.degree≤D)(hBS:B.size≤D)(hBD:B.degree≤D)
    (hA:CurveScalarFormula S f A)(hB:CurveScalarFormula S g B):
    ∃C:SAExpr 2,C.size≤cadExistBlockBudget 2 2 (2*D+4)∧C.degree≤cadExistBlockBudget 2 2 (2*D+4)∧
      CurveScalarFormula S (fun t=>f t/(σ*g t)) C:=by
  have hBound:=curveScalarRatioRaw_bound A B σ hAS hAD hBS hBD
  obtain ⟨C,hCS,hCD,hC⟩:=actual_cad_quantitative_block_existential (n:=2) (m:=2) (curveScalarRatioRaw A B σ) hBound.1 hBound.2
  refine ⟨C,hCS,hCD,fun t w=>?_⟩
  rw [hC]
  have hTuple:∀z:Ambient 2,concatAmbient (scalarGraphPoint t w) z=cadTuplePoint (scalarPoint t) ![w,z 0,z 1]:=by
    intro z;ext i;fin_cases i <;> rfl
  simp_rw [hTuple,curveScalarRatioRaw_exact,show ∀u,A.holds (scalarGraphPoint t u)↔t∈S∧u=f t from hA t,show ∀v,B.holds (scalarGraphPoint t v)↔t∈S∧v=g t from hB t]
  constructor
  · rintro ⟨z,⟨ht,hu⟩,⟨_,hv⟩,hEq⟩
    refine ⟨ht,(eq_div_iff (mul_ne_zero hσ (hNZ t ht))).mpr ?_⟩
    simpa [hu,hv] using hEq
  · rintro ⟨ht,rfl⟩
    exact ⟨scalarGraphPoint (f t) (g t),⟨ht,rfl⟩,⟨ht,rfl⟩,div_mul_cancel₀ _ (mul_ne_zero hσ (hNZ t ht))⟩

def curveScalarAbsLeRaw (A B:SAExpr 2):SAExpr 3:=
  .conj (A.subst (cadTupleSelect (n:=1) (k:=2) ![0]))
    (.conj (B.subst (cadTupleSelect (n:=1) (k:=2) ![1]))
      (.neg (.gtZero (cadTupleVar (n:=1) (k:=2) 0^2-cadTupleVar 1^2))))

theorem curveScalarAbsLeRaw_exact (A B:SAExpr 2)(t u v:ℝ):
    (curveScalarAbsLeRaw A B).holds (cadTuplePoint (scalarPoint t) ![u,v])↔
      A.holds (scalarGraphPoint t u)∧B.holds (scalarGraphPoint t v)∧|u|≤|v|:=by
  simp only [curveScalarAbsLeRaw,SAExpr.holds,cadTupleSelectExpr_exact]
  have h1:(![u,v]:Fin 2→ℝ)∘(![0]:Fin 1→Fin 2)=![u]:=by funext i;fin_cases i;rfl
  have h2:(![u,v]:Fin 2→ℝ)∘(![1]:Fin 1→Fin 2)=![v]:=by funext i;fin_cases i;rfl
  rw [h1,h2]
  have h3:∀z:ℝ,cadTuplePoint (scalarPoint t) ![z]=scalarGraphPoint t z:=by
    intro z;ext i;fin_cases i <;> rfl
  rw [h3,h3]
  have H:saEval (cadTupleVar (n:=1) (k:=2) 0^2-cadTupleVar 1^2)
      (cadTuplePoint (scalarPoint t) ![u,v])=u^2-v^2:=by
    simp [saEval,cadTupleVar]
    rfl
  change _∧_∧¬ 0<saEval (cadTupleVar (n:=1) (k:=2) 0^2-cadTupleVar 1^2) (cadTuplePoint (scalarPoint t) ![u,v]) ↔ _
  rw [H,not_lt,sub_nonpos,←sq_abs u,←sq_abs v,sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)]

theorem curveScalarAbsLeRaw_bound {D:ℕ}(A B:SAExpr 2)
    (hAS:A.size≤D)(hAD:A.degree≤D)(hBS:B.size≤D)(hBD:B.degree≤D):
    (curveScalarAbsLeRaw A B).size≤2*D+4∧(curveScalarAbsLeRaw A B).degree≤2*D+4:=by
  have h1:(A.subst (cadTupleSelect (n:=1) (k:=2) ![0])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree ![0]) _).trans (by simpa using hAD)
  have h2:(B.subst (cadTupleSelect (n:=1) (k:=2) ![1])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree ![1]) _).trans (by simpa using hBD)
  have h3:(cadTupleVar (n:=1) (k:=2) 0^2-cadTupleVar 1^2).totalDegree≤2:=by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [cadTupleVar])
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [cadTupleVar])
  unfold curveScalarAbsLeRaw
  simp only [SAExpr.size,SAExpr.degree,SAExpr.subst_size]
  exact ⟨by omega,max_le (h1.trans (by omega)) (max_le (h2.trans (by omega)) (h3.trans (by omega)))⟩

/-- The actual greatest-component selection predicates are univariate
Boolean formulas, before any of the observed labels are selected. -/
theorem actual_curve_scalar_abs_le_formula {S:Set ℝ}{f g:ℝ→ℝ}{D:ℕ}
    (A B:SAExpr 2)(hAS:A.size≤D)(hAD:A.degree≤D)(hBS:B.size≤D)(hBD:B.degree≤D)
    (hA:CurveScalarFormula S f A)(hB:CurveScalarFormula S g B):
    ∃C:SAExpr 1,C.size≤cadExistBlockBudget 1 2 (2*D+4)∧C.degree≤cadExistBlockBudget 1 2 (2*D+4)∧
      ∀t,C.holds (scalarPoint t)↔t∈S∧|f t|≤|g t|:=by
  have hBound:=curveScalarAbsLeRaw_bound A B hAS hAD hBS hBD
  obtain ⟨C,hCS,hCD,hC⟩:=actual_cad_quantitative_block_existential (n:=1) (m:=2) (curveScalarAbsLeRaw A B) hBound.1 hBound.2
  refine ⟨C,hCS,hCD,fun t=>?_⟩
  rw [hC]
  have hTuple:∀z:Ambient 2,concatAmbient (scalarPoint t) z=cadTuplePoint (scalarPoint t) ![z 0,z 1]:=by
    intro z;ext i;fin_cases i <;> rfl
  simp_rw [hTuple,curveScalarAbsLeRaw_exact,show ∀u,A.holds (scalarGraphPoint t u)↔t∈S∧u=f t from hA t,show ∀v,B.holds (scalarGraphPoint t v)↔t∈S∧v=g t from hB t]
  constructor
  · rintro ⟨z,⟨ht,hu⟩,⟨_,hv⟩,hEq⟩
    exact ⟨ht,by simpa [hu,hv] using hEq⟩
  · rintro ⟨ht,hLe⟩
    exact ⟨scalarGraphPoint (f t) (g t),⟨ht,rfl⟩,⟨ht,rfl⟩,hLe⟩

end
end R604
