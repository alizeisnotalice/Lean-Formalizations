module
public import R533.ActualContactDifferentialIdentity

@[expose] public section
namespace R533.Actual
open Polynomial MvPolynomial Finset
open scoped BigOperators
noncomputable section

abbrev ContactVariable (R U I:Type*):Type _:=R ⊕ ((U ⊕ I) ⊕ (I ⊕ Unit))

def contactRealVar {R U I:Type*}(r:R):ContactVariable R U I:=Sum.inl r

def contactInvertibleVar {R U I:Type*}(u:U ⊕ I):ContactVariable R U I:=Sum.inr (Sum.inl u)

def contactWeightVar {R U I:Type*}(i:I):ContactVariable R U I:=Sum.inr (Sum.inr (Sum.inl i))

def contactInverseVar {R U I:Type*}:ContactVariable R U I:=Sum.inr (Sum.inr (Sum.inr ()))

variable {F R U I K:Type*}[Field F][Field K][Fintype U][Fintype I][DecidableEq U][DecidableEq I]

abbrev ContactPolyType (F R U I:Type*)[Field F]:Type _:=MvPolynomial (ContactVariable R U I) F[X]

def contactUnitIndex (i:I)(j:Option U):U ⊕ I:=j.elim (Sum.inr i) Sum.inl

def contactInversePoly (u:U ⊕ I):ContactPolyType F R U I:=
  MvPolynomial.X contactInverseVar * ∏v∈(Finset.univ.erase u),MvPolynomial.X (contactInvertibleVar v)

def contactInvEquation : ContactPolyType F R U I:=
  MvPolynomial.X contactInverseVar * ∏v:U ⊕ I,MvPolynomial.X (contactInvertibleVar v) -1

/-- One inverse variable suffices for the product of all Laurent variables,
exactly as in the original contact system. -/
def contactExprPolynomial (i:I):ContactExpr F R (Option U)→ContactPolyType F R U I
  | .const a=>MvPolynomial.C (Polynomial.C a)
  | .realVar r=>MvPolynomial.X (contactRealVar r)
  | .unitVar j=>MvPolynomial.X (contactInvertibleVar (contactUnitIndex i j))
  | .invVar j=>contactInversePoly (contactUnitIndex i j)
  | .add p q=>contactExprPolynomial i p+contactExprPolynomial i q
  | .mul p q=>contactExprPolynomial i p*contactExprPolynomial i q

def contactPolyEval (ρ:F[X]→+*K)(a:ContactVariable R U I→K):
    ContactPolyType F R U I→+*K:=MvPolynomial.eval₂Hom ρ a

@[simp] theorem contactPolyEval_X (ρ:F[X]→+*K)(a:ContactVariable R U I→K)(i:ContactVariable R U I):
    contactPolyEval ρ a (MvPolynomial.X i)=a i:=by simp[contactPolyEval]


def contactAssignmentReal (a:ContactVariable R U I→K):R→K:=fun r=>a (contactRealVar r)

def contactAssignmentUnit (a:ContactVariable R U I→K):U→K:=fun u=>a (contactInvertibleVar (Sum.inl u))

def contactAssignmentZ (a:ContactVariable R U I→K):I→K:=fun i=>a (contactInvertibleVar (Sum.inr i))

def contactAssignmentWeight (a:ContactVariable R U I→K):I→K:=fun i=>a (contactWeightVar i)

theorem contactInvEquation_eval (ρ:F[X]→+*K)(a:ContactVariable R U I→K):
    contactPolyEval ρ a (contactInvEquation (F:=F ) (R:=R ) (U:=U ) (I:=I))=
      a contactInverseVar*(∏v:U ⊕ I,a (contactInvertibleVar v))-1:=by
  unfold contactInvEquation
  rw[map_sub,map_mul,map_prod,map_one]
  simp only[contactPolyEval_X]

theorem contactInvEquation_product (ρ:F[X]→+*K)(a:ContactVariable R U I→K)
    (h:contactPolyEval ρ a (contactInvEquation (F:=F ) (R:=R ) (U:=U ) (I:=I))=0):
    a contactInverseVar*(∏v:U ⊕ I,a (contactInvertibleVar v))=1:=by
  rw[contactInvEquation_eval] at h
  exact sub_eq_zero.mp h

theorem contactInvEquation_nonzero (ρ:F[X]→+*K)(a:ContactVariable R U I→K)
    (h:contactPolyEval ρ a (contactInvEquation (F:=F ) (R:=R ) (U:=U ) (I:=I))=0)
    (j:U ⊕ I):a (contactInvertibleVar j)≠0:=by
  have hP:=contactInvEquation_product ρ a h
  intro H
  have hG:(∏v:U ⊕ I,a (contactInvertibleVar v))=0:=by
    rw[←Finset.prod_erase_mul _ _ (Finset.mem_univ j),H,mul_zero]
  rw[hG,mul_zero] at hP
  exact zero_ne_one hP

theorem contactInversePoly_eval (ρ:F[X]→+*K)(a:ContactVariable R U I→K)
    (h:contactPolyEval ρ a (contactInvEquation (F:=F ) (R:=R ) (U:=U ) (I:=I))=0)(j:U ⊕ I):
    contactPolyEval ρ a (contactInversePoly (F:=F ) (R:=R) j)=(a (contactInvertibleVar j))⁻¹:=by
  have hP:=contactInvEquation_product ρ a h
  have hn:=contactInvEquation_nonzero ρ a h j
  unfold contactInversePoly
  rw[map_mul,map_prod]
  simp only[contactPolyEval_X]
  change a contactInverseVar*(∏v∈Finset.univ.erase j,a (contactInvertibleVar v))=(a (contactInvertibleVar j))⁻¹
  rw[←one_div]
  apply (eq_div_iff hn).2
  rw[mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  exact hP

theorem contactExprPolynomial_eval (ρ:F[X]→+*K)(a:ContactVariable R U I→K)
    (h:contactPolyEval ρ a (contactInvEquation (F:=F ) (R:=R ) (U:=U ) (I:=I))=0)
    (i:I)(E:ContactExpr F R (Option U)):
    contactPolyEval ρ a (contactExprPolynomial i E)=
      contactEval (ρ.comp Polynomial.C) E (contactAssignmentReal a) (contactAssignmentUnit a) (contactAssignmentZ a i):=by
  induction E with
  | const c=>simp[contactExprPolynomial,contactPolyEval,contactEval,ContactExpr.eval]
  | realVar r=>simp[contactExprPolynomial,contactPolyEval,contactEval,ContactExpr.eval,contactAssignmentReal]
  | unitVar j=>
    cases j <;> simp[contactExprPolynomial,contactPolyEval,contactEval,ContactExpr.eval,
      contactUnitValues,contactUnitIndex,contactAssignmentUnit,contactAssignmentZ]
  | invVar j=>
    rw[contactExprPolynomial,contactInversePoly_eval ρ a h]
    cases j <;> simp[contactEval,ContactExpr.eval,contactUnitValues,contactUnitIndex,
      contactAssignmentUnit,contactAssignmentZ]
  | add E G hE hG=>
    simp[contactExprPolynomial,contactEval,ContactExpr.eval] at *
    rw[hE,hG]
  | mul E G hE hG=>
    simp[contactExprPolynomial,contactEval,ContactExpr.eval] at *
    rw[hE,hG]

end
end R533.Actual

