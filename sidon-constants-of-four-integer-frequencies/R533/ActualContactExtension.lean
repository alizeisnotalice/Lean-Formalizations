module
public import R533.ActualContactFiniteProjection

@[expose] public section
namespace R533.Actual
open Polynomial MvPolynomial Finset Set
open scoped BigOperators
noncomputable section

variable {F K R U I:Type*}[Field F][Field K][CharZero F][CharZero K][Fintype R][Fintype U][Fintype I]
  [DecidableEq R][DecidableEq U][DecidableEq I]

/-- The very same rational eliminant works in every extension field, not
merely for rational parameters or contacts. -/
theorem actual_contact_extension_root (E:ContactExpr F R (Option U)):
    ∃p:F[X],p≠0∧∀(ι:F→+*K)(T:K)(x:R→K)(u:U→K)(z w:I→K),
      ActualContactCritical ι E x u z w T→p.eval₂ ι T=0:=by
  obtain ⟨p,hp,hP⟩:=actual_contact_nonzero_eliminant (I:=I) E
  refine ⟨p,hp,?_⟩
  intro ι T x u z w h
  let a:=contactFieldAssignment x u z w
  let ρ:=Polynomial.eval₂RingHom ι T
  have hInv:=contactFieldAssignment_inv (Polynomial.evalRingHom T) x u z w h.unit_ne_zero h.contact_ne_zero
  have hInv' : contactPolyEval ρ a (contactInvEquation (F:=F) (R:=R) (U:=U) (I:=I))=0:=by
    rw[contactInvEquation_eval]
    rw[contactInvEquation_eval] at hInv
    exact hInv
  have hC:ActualContactCritical (ρ.comp Polynomial.C) E (contactAssignmentReal a)
      (contactAssignmentUnit a) (contactAssignmentZ a) (contactAssignmentWeight a) (ρ Polynomial.X):=by
    have hρ:ρ.comp Polynomial.C=ι:=Polynomial.eval₂RingHom_comp_C ι T
    have hρX:ρ Polynomial.X=T:=Polynomial.eval₂_X ι T
    have hx:contactAssignmentReal a=x:=rfl
    have hu:contactAssignmentUnit a=u:=rfl
    have hz:contactAssignmentZ a=z:=rfl
    have hw:contactAssignmentWeight a=w:=rfl
    rw[hx,hu,hz,hw,hρ,hρX]
    exact h
  have ha:∀q∈contactPolynomialSystem (I:=I) E,contactPolyEval ρ a q=0:=
    (contactPolynomialSystem_iff E ρ a).2 ⟨hInv',hC⟩
  have hKer:Ideal.span (contactPolynomialSystem (I:=I) E)≤RingHom.ker (contactPolyEval ρ a):=
    Ideal.span_le.2 fun q hq=>ha q hq
  have H:=hKer hP
  change contactPolyEval ρ a (MvPolynomial.C p)=0 at H
  rw[contactPolyEval_C] at H
  exact H

end
end R533.Actual
