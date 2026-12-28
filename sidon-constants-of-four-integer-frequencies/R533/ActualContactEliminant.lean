module
public import R533.ActualContactFullExtremum
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section
namespace R533.Actual
open Polynomial MvPolynomial Finset Set
open scoped BigOperators
noncomputable section

variable {F K R U I:Type*}[Field F][DecidableEq F][Field K][CharZero F][CharZero K][Fintype R][Fintype U][Fintype I]
  [DecidableEq R][DecidableEq U][DecidableEq I]

def contactEliminationIdeal (E:ContactExpr F R (Option U)):Ideal F[X]:=
  (Ideal.span (contactPolynomialSystem (I:=I) E)).comap (MvPolynomial.C (σ:=ContactVariable R U I))

def contactEliminationGenerator (E:ContactExpr F R (Option U)):F[X]:=
  Submodule.IsPrincipal.generator (contactEliminationIdeal (I:=I) E)

theorem contactEliminationGenerator_mem (E:ContactExpr F R (Option U)):
    MvPolynomial.C (σ:=ContactVariable R U I) (contactEliminationGenerator (I:=I) E) ∈
      Ideal.span (contactPolynomialSystem (I:=I) E):=
  Submodule.IsPrincipal.generator_mem (contactEliminationIdeal (I:=I) E)

theorem contactEliminationGenerator_ne_zero (E:ContactExpr F R (Option U)):
    contactEliminationGenerator (I:=I) E≠0:=by
  obtain ⟨p,hp,hmem⟩:=actual_contact_nonzero_eliminant (I:=I) E
  have hP:p∈contactEliminationIdeal (I:=I) E:=hmem
  intro h
  change Submodule.IsPrincipal.generator (contactEliminationIdeal (I:=I) E)=0 at h
  have hBot:contactEliminationIdeal (I:=I) E=⊥:= (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).2 h
  rw[hBot,Ideal.mem_bot] at hP
  exact hp hP

/-- Exact square-free eliminant, with the standard polynomial normalization
of the generator of the elimination ideal. -/
def contactExactEliminant (E:ContactExpr F R (Option U)):F[X]:=
  UniqueFactorizationMonoid.radical (contactEliminationGenerator (I:=I) E)

theorem contactExactEliminant_ne_zero (E:ContactExpr F R (Option U)):
    contactExactEliminant (I:=I) E≠0:=UniqueFactorizationMonoid.radical_ne_zero

theorem contactExactEliminant_squarefree (E:ContactExpr F R (Option U)):
    Squarefree (contactExactEliminant (I:=I) E):=UniqueFactorizationMonoid.squarefree_radical

theorem contact_polynomial_ideal_root (E:ContactExpr F R (Option U))
    (ι:F→+*K)(T:K)(x:R→K)(u:U→K)(z w:I→K)
    (h:ActualContactCritical ι E x u z w T)(p:F[X])
    (hp:MvPolynomial.C p∈Ideal.span (contactPolynomialSystem (I:=I) E)):
    p.eval₂ ι T=0:=by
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
  have H:=hKer hp
  change contactPolyEval ρ a (MvPolynomial.C p)=0 at H
  rw[contactPolyEval_C] at H
  exact H

theorem radical_eval₂_zero {p:F[X]}(hp:p≠0)(ι:F→+*K)(T:K)(h:p.eval₂ ι T=0):
    (UniqueFactorizationMonoid.radical p).eval₂ ι T=0:=by
  obtain ⟨n,q,hq⟩:=UniqueFactorizationMonoid.exists_dvd_radical_self_pow hp
  have H:=congrArg (Polynomial.eval₂RingHom ι T) hq
  rw[map_pow,map_mul] at H
  change (UniqueFactorizationMonoid.radical p).eval₂ ι T ^ n=p.eval₂ ι T*q.eval₂ ι T at H
  rw[h,zero_mul] at H
  by_contra hNe
  exact pow_ne_zero _ hNe H

theorem actual_contact_exactEliminant_root (E:ContactExpr F R (Option U))
    (ι:F→+*K)(T:K)(x:R→K)(u:U→K)(z w:I→K)
    (h:ActualContactCritical ι E x u z w T):
    (contactExactEliminant (I:=I) E).eval₂ ι T=0:=
  radical_eval₂_zero (contactEliminationGenerator_ne_zero (I:=I) E) ι T
    (contact_polynomial_ideal_root E ι T x u z w h _ (contactEliminationGenerator_mem E))

end
end R533.Actual
