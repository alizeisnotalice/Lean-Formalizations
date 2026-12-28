module
public import R533.ActualContactGenericEmpty

@[expose] public section
namespace R533.Actual
open Polynomial MvPolynomial Finset Set
open scoped BigOperators
noncomputable section

variable {F R U I:Type*}[Field F][CharZero F][Fintype R][Fintype U][Fintype I]
  [DecidableEq R][DecidableEq U][DecidableEq I]

def contactFieldAssignment (x:R→F)(u:U→F)(z w:I→F):ContactVariable R U I→F:=
  Sum.elim x (Sum.elim (Sum.elim u z)
    (Sum.elim w (fun _=>(∏v:U ⊕ I,Sum.elim u z v)⁻¹)))

theorem contactFieldAssignment_inv (ρ:F[X]→+*F)(x:R→F)(u:U→F)(z w:I→F)
    (hu:∀j,u j≠0)(hz:∀i,z i≠0):
    contactPolyEval ρ (contactFieldAssignment x u z w) (contactInvEquation (F:=F) (R:=R) (U:=U) (I:=I))=0:=by
  rw[contactInvEquation_eval]
  have hInv:contactFieldAssignment x u z w contactInverseVar=(∏v:U ⊕ I,Sum.elim u z v)⁻¹:=rfl
  rw[hInv]
  have hProd:(∏v:U ⊕ I,contactFieldAssignment x u z w (contactInvertibleVar v))=(∏v:U ⊕ I,Sum.elim u z v):=by
    rfl
  rw[hProd]
  have hP:(∏v:U ⊕ I,Sum.elim u z v)≠0:=Finset.prod_ne_zero_iff.2 (fun j _=>by cases j with
    | inl i=>exact hu i
    | inr i=>exact hz i)
  rw[inv_mul_cancel₀ hP,sub_self]

theorem actual_contact_solution_polynomial (E:ContactExpr F R (Option U))
    (x:R→F)(u:U→F)(z w:I→F)(T:F)
    (h:ActualContactCritical (RingHom.id F) E x u z w T):
    ∀p∈contactPolynomialSystem (I:=I) E,contactSpecialEval T (contactFieldAssignment x u z w) p=0:=by
  let a:=contactFieldAssignment x u z w
  let ρ:=Polynomial.evalRingHom T
  have hInv:=contactFieldAssignment_inv ρ x u z w h.unit_ne_zero h.contact_ne_zero
  have hx:contactAssignmentReal a=x:=rfl
  have hu:contactAssignmentUnit a=u:=rfl
  have hz:contactAssignmentZ a=z:=rfl
  have hw:contactAssignmentWeight a=w:=rfl
  have hρ:ρ.comp Polynomial.C=RingHom.id F:=by ext r;simp[ρ]
  have hρX:ρ Polynomial.X=T:=Polynomial.eval_X
  have hC:ActualContactCritical (ρ.comp Polynomial.C) E (contactAssignmentReal a)
      (contactAssignmentUnit a) (contactAssignmentZ a) (contactAssignmentWeight a) (ρ Polynomial.X):=by
    rw[hx,hu,hz,hw,hρ,hρX]
    exact h
  exact (contactPolynomialSystem_iff E ρ a).2 ⟨hInv,hC⟩

/-- Literally the finite-value part of original Lemma 9.1, valid over any
characteristic-zero field, with the inverse-product equation and every
ordinary/logarithmic stationary equation checked. The degree bound is
a separate statement and not claimed here. -/
theorem actual_contact_finite_projection (E:ContactExpr F R (Option U)):
    ∃p:F[X],p≠0∧∀T:F,∀x:R→F,∀u:U→F,∀z w:I→F,
      ActualContactCritical (RingHom.id F) E x u z w T→p.IsRoot T:=by
  obtain ⟨p,hp,hP⟩:=actual_contact_nonzero_eliminant (I:=I) E
  exact ⟨p,hp,fun T x u z w h=>contact_eliminant_at_solution hP T
    (contactFieldAssignment x u z w) (actual_contact_solution_polynomial E x u z w T h)⟩

def contactProjectedValues (E:ContactExpr F R (Option U)):Set F:=
  {T|∃x:R→F,∃u:U→F,∃z w:I→F,ActualContactCritical (RingHom.id F) E x u z w T}

theorem actual_contact_projectedValues_finite (E:ContactExpr F R (Option U)):
    (contactProjectedValues (I:=I) E).Finite:=by
  obtain ⟨p,hp,hP⟩:=actual_contact_finite_projection (I:=I) E
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  rintro T ⟨x,u,z,w,h⟩
  exact hP T x u z w h

end
end R533.Actual
