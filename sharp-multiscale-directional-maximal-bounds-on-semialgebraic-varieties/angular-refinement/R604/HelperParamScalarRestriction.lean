module
public import R604.HelperParamScalarOrder

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def paramScalarDomainFormula {k D:ℕ}(A:SAExpr (k+1))(hS:A.size≤D)(hD:A.degree≤D):SAExpr k:=
  cadExistsFormula A hS hD

theorem paramScalarDomainFormula_exact {k D:ℕ}{S:Set (Ambient k)}{f:Ambient k→ℝ}
    (A:SAExpr (k+1))(hS:A.size≤D)(hD:A.degree≤D)(hA:ParamScalarFormula S f A)(x:Ambient k):
    (paramScalarDomainFormula A hS hD).holds x↔x∈S:=by
  unfold paramScalarDomainFormula
  rw [cadExistsFormula_exact]
  simp_rw [←paramTuple_one,show ∀u,A.holds (cadTuplePoint x ![u])↔x∈S∧u=f x from hA x]
  exact ⟨fun ⟨_,h,_⟩=>h,fun h=>⟨f x,h,rfl⟩⟩

def paramScalarSignedRaw {k:ℕ}(A:SAExpr (k+1))(σ:ℝ):SAExpr (k+1):=
  .conj A (.gtZero (MvPolynomial.C σ*cadTupleVar (n:=k) (k:=1) 0))

theorem actual_param_scalar_signed_formula {k D:ℕ}{S:Set (Ambient k)}{f:Ambient k→ℝ}
    (A:SAExpr (k+1))(σ:ℝ)(hAS:A.size≤D)(hAD:A.degree≤D)(hA:ParamScalarFormula S f A):
    ∃C:SAExpr k,C.size≤cadQEBudget k (D+2)∧C.degree≤cadQEBudget k (D+2)∧
      ∀x,C.holds x↔x∈S∧0<σ*f x:=by
  have hS:(paramScalarSignedRaw A σ).size≤D+2:=by simp [paramScalarSignedRaw,SAExpr.size];omega
  have hD:(paramScalarSignedRaw A σ).degree≤D+2:=by
    simp only [paramScalarSignedRaw,SAExpr.degree]
    apply max_le (hAD.trans (by omega))
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [cadTupleVar])
  let C:=cadExistsFormula (paramScalarSignedRaw A σ) hS hD
  have hC:=cadExistsFormula_bound (paramScalarSignedRaw A σ) hS hD
  refine ⟨C,hC.1,hC.2,fun x=>?_⟩
  unfold C
  rw [cadExistsFormula_exact]
  simp_rw [←paramTuple_one]
  have hEq:∀u,(paramScalarSignedRaw A σ).holds (cadTuplePoint x ![u])↔(x∈S∧u=f x)∧0<σ*u:=by
    intro u
    change A.holds (cadTuplePoint x ![u])∧0<saEval (MvPolynomial.C σ*cadTupleVar (n:=k) (k:=1) 0) _↔_
    rw [hA x u]
    simp [saEval,cadTupleVar,cadTuplePoint_suffix]
  simp_rw [hEq]
  exact ⟨fun ⟨u,⟨hx,hu⟩,hp⟩=>⟨hx,hu ▸ hp⟩,fun ⟨hx,hp⟩=>⟨f x,⟨hx,rfl⟩,hp⟩⟩

def paramBaseLift {k:ℕ}(B:SAExpr k):SAExpr (k+1):=
  B.subst (fun i=>MvPolynomial.X (Fin.castAdd 1 i))

theorem paramBaseLift_exact {k:ℕ}(B:SAExpr k)(x:Ambient k)(z:ℝ):
    (paramBaseLift B).holds (cadTuplePoint x ![z])↔B.holds x:=by
  unfold paramBaseLift
  rw [SAExpr.subst_holds]
  have H:saPolynomialMap (fun i:Fin k=>MvPolynomial.X (Fin.castAdd 1 i)) (cadTuplePoint x ![z])=x:=by
    ext i
    simp [saPolynomialMap,saEval,cadTuplePoint_base]
  rw [H]

theorem paramBaseLift_bound {k D:ℕ}(B:SAExpr k)(hS:B.size≤D)(hD:B.degree≤D):
    (paramBaseLift B).size≤D∧(paramBaseLift B).degree≤D:=by
  unfold paramBaseLift
  exact ⟨by rwa [SAExpr.subst_size],(SAExpr.subst_degree _ (fun i=>show (MvPolynomial.X (Fin.castAdd 1 i):MvPolynomial (Fin (k+1)) ℝ).totalDegree≤1 by simp) _).trans (by simpa using hD)⟩

def paramScalarRestrict {k:ℕ}(A:SAExpr (k+1))(B:SAExpr k):SAExpr (k+1):=
  .conj A (paramBaseLift B)

theorem paramScalarRestrict_exact {k:ℕ}{S:Set (Ambient k)}{f:Ambient k→ℝ}
    (A:SAExpr (k+1))(B:SAExpr k)(hA:ParamScalarFormula S f A):
    ParamScalarFormula (S∩B.denotation) f (paramScalarRestrict A B):=by
  intro x z
  simp only [paramScalarRestrict,SAExpr.holds,paramBaseLift_exact]
  rw [hA x z]
  change (x∈S∧z=f x)∧B.holds x↔(x∈S∧B.holds x)∧z=f x
  tauto

theorem paramScalarRestrict_bound {k D E:ℕ}(A:SAExpr (k+1))(B:SAExpr k)
    (hAS:A.size≤D)(hAD:A.degree≤D)(hBS:B.size≤E)(hBD:B.degree≤E):
    (paramScalarRestrict A B).size≤D+E+1∧(paramScalarRestrict A B).degree≤D+E+1:=by
  have hB:=paramBaseLift_bound B hBS hBD
  unfold paramScalarRestrict
  simp only [SAExpr.size,SAExpr.degree]
  exact ⟨by omega,max_le (hAD.trans (by omega)) (hB.2.trans (by omega))⟩

end
end R604
