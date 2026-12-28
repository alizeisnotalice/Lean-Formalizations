module
public import R533.ActualContactRationalDerivation
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
namespace R533.Actual
open Polynomial MvPolynomial Set
noncomputable section

variable {F:Type*}[Field F]{σ:Type*}

def contactGenericIdeal (S:Set (MvPolynomial σ F[X])):Ideal (MvPolynomial σ (ContactBase F)):=
  (Ideal.span S).map (MvPolynomial.map (algebraMap F[X] (ContactBase F)))

theorem contact_eliminant_from_top (S:Set (MvPolynomial σ F[X]))
    (h:contactGenericIdeal S=⊤):
    ∃p:F[X],p≠0∧MvPolynomial.C p∈Ideal.span S:=by
  letI:Algebra (MvPolynomial σ F[X]) (MvPolynomial σ (ContactBase F)):=MvPolynomial.algebraMvPolynomial
  let M:Submonoid (MvPolynomial σ F[X]):=(nonZeroDivisors F[X]).map (MvPolynomial.C (σ:=σ))
  letI:IsLocalization M (MvPolynomial σ (ContactBase F)) :=MvPolynomial.isLocalization (nonZeroDivisors F[X]) (ContactBase F)
  have hTop: (Ideal.span S).map (algebraMap (MvPolynomial σ F[X]) (MvPolynomial σ (ContactBase F)))=⊤:=h
  have hOne:algebraMap (MvPolynomial σ F[X]) (MvPolynomial σ (ContactBase F)) 1∈
      (Ideal.span S).map (algebraMap (MvPolynomial σ F[X]) (MvPolynomial σ (ContactBase F))):=by rw[hTop];trivial
  obtain ⟨m,hm,hmem⟩:=(IsLocalization.algebraMap_mem_map_algebraMap_iff M
    (MvPolynomial σ (ContactBase F)) (Ideal.span S) 1).1 hOne
  rw[mul_one] at hmem
  obtain ⟨p,hp,rfl⟩:=hm
  exact ⟨p,nonZeroDivisors.ne_zero hp,hmem⟩

def contactSpecialEval (t:F)(x:σ→F):MvPolynomial σ F[X]→+*F:=
  MvPolynomial.eval₂Hom (Polynomial.evalRingHom t) x

theorem contact_eliminant_at_solution {S:Set (MvPolynomial σ F[X])}{p:F[X]}
    (hp:MvPolynomial.C p∈Ideal.span S)(t:F)(x:σ→F)
    (hx:∀q∈S,contactSpecialEval t x q=0):p.IsRoot t:=by
  have hKer:Ideal.span S≤RingHom.ker (contactSpecialEval t x):=Ideal.span_le.2 fun q hq=>hx q hq
  have H:=hKer hp
  change contactSpecialEval t x (MvPolynomial.C p)=0 at H
  simpa [contactSpecialEval,Polynomial.IsRoot] using H

theorem contact_finite_projection_from_top (S:Set (MvPolynomial σ F[X]))
    (h:contactGenericIdeal S=⊤):
    ∃p:F[X],p≠0∧∀t:F,(∃x:σ→F,∀q∈S,contactSpecialEval t x q=0)→p.IsRoot t:=by
  obtain ⟨p,hp,hmem⟩:=contact_eliminant_from_top S h
  exact ⟨p,hp,fun t ⟨x,hx⟩=>contact_eliminant_at_solution hmem t x hx⟩

theorem contact_generic_point_of_proper (S:Set (MvPolynomial σ F[X]))(h:contactGenericIdeal S≠⊤):
    ∃I:Ideal (MvPolynomial σ (ContactBase F)),I.IsMaximal∧
      ∀p∈S,Ideal.Quotient.mk I (MvPolynomial.map (algebraMap F[X] (ContactBase F)) p)=0:=by
  obtain ⟨I,hI,hLe⟩:=Ideal.exists_le_maximal _ h
  refine ⟨I,hI,fun p hp=>?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply hLe
  unfold contactGenericIdeal
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span hp)

theorem contact_generic_residue_finite [Finite σ]
    (I:Ideal (MvPolynomial σ (ContactBase F)))(hI:I.IsMaximal):
    letI:Field ((MvPolynomial σ (ContactBase F))⧸I):=Ideal.Quotient.field I
    FiniteDimensional (ContactBase F) ((MvPolynomial σ (ContactBase F))⧸I):=by
  letI:I.IsMaximal:=hI
  letI:Field ((MvPolynomial σ (ContactBase F))⧸I):=Ideal.Quotient.field I
  exact finite_of_finite_type_of_isJacobsonRing _ _

end
end R533.Actual
