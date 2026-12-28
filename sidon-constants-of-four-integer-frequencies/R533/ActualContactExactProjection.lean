module
public import R533.ActualContactResidueLift

@[expose] public section
namespace R533.Actual
open Polynomial MvPolynomial Finset Set
open scoped BigOperators
noncomputable section

variable {F K R U I:Type*}[Field F][DecidableEq F][Field K][Algebra F K][IsAlgClosed K]
  [CharZero F][CharZero K][Fintype R][Fintype U][Fintype I]
  [DecidableEq R][DecidableEq U][DecidableEq I]

/-- Exact projection, not just inclusion of contact values in a finite
root set. Every root of the square-free rational eliminant is realized by
the original complexified Laurent contact equations. -/
theorem actual_contact_exact_projection (E:ContactExpr F R (Option U))(t:K):
    (contactExactEliminant (I:=I) E).eval₂ (algebraMap F K) t=0↔
      ∃x:R→K,∃u:U→K,∃z w:I→K,ActualContactCritical (algebraMap F K) E x u z w t:=by
  constructor
  · intro ht
    let g:=contactEliminationGenerator (I:=I) E
    have hg:g≠0:=contactEliminationGenerator_ne_zero E
    have ht':(UniqueFactorizationMonoid.radical g).eval₂ (algebraMap F K) t=0:=ht
    have hRoot:Polynomial.aeval t g=0:=by
      obtain ⟨h,hh⟩:=UniqueFactorizationMonoid.radical_dvd_self (a:=g)
      rw[hh,map_mul]
      change (UniqueFactorizationMonoid.radical g).eval₂ (algebraMap F K) t * Polynomial.aeval t h=0
      rw[ht',zero_mul]
    have htalg:IsIntegral F t:=IsAlgebraic.isIntegral ⟨g,hg,hRoot⟩
    let q:=minpoly F t
    have hq:Irreducible q:=minpoly.irreducible htalg
    have hD:q∣g:=minpoly.dvd F t hRoot
    have hProper:=contact_factor_specialization_proper (I:=I) E q hq.not_isUnit hD
    obtain ⟨a,ha⟩:=contact_actual_specialized_point (contactPolynomialSystem (I:=I) E) q hq t
      (minpoly.aeval F t) hProper
    let ρ:=Polynomial.eval₂RingHom (algebraMap F K) t
    have hA:∀p∈contactPolynomialSystem (I:=I) E,contactPolyEval ρ a p=0:=ha
    have hC:ActualContactCritical (ρ.comp Polynomial.C) E (contactAssignmentReal a)
      (contactAssignmentUnit a) (contactAssignmentZ a) (contactAssignmentWeight a) (ρ Polynomial.X):=
      ((contactPolynomialSystem_iff E ρ a).1 hA).2
    have hρ:ρ.comp Polynomial.C=algebraMap F K:=Polynomial.eval₂RingHom_comp_C (algebraMap F K) t
    have hX:ρ Polynomial.X=t:=Polynomial.eval₂_X (algebraMap F K) t
    rw[hρ,hX] at hC
    exact ⟨_,_,_,_,hC⟩
  · rintro ⟨x,u,z,w,h⟩
    exact actual_contact_exactEliminant_root E (algebraMap F K) t x u z w h


end
end R533.Actual
