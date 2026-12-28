module
public import R533.ActualContactSelectionRule
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section
namespace R533.Actual
open Polynomial MvPolynomial Finset Set
open scoped BigOperators
noncomputable section

variable {F R U I:Type*}[Field F][DecidableEq F][CharZero F][Fintype R][Fintype U][Fintype I]
  [DecidableEq R][DecidableEq U][DecidableEq I]

/-- A nonunit factor of the nonzero elimination generator has a genuine
proper specialized ideal. Otherwise cancelling it lowers the generator. -/
theorem contact_factor_specialization_proper (E:ContactExpr F R (Option U))
    (q:F[X])(hq:¬IsUnit q)(hDiv:q∣contactEliminationGenerator (I:=I) E):
    Ideal.span (contactPolynomialSystem (I:=I) E) ⊔
      Ideal.span {MvPolynomial.C (σ:=ContactVariable R U I) q}≠⊤:=by
  let J:=Ideal.span (contactPolynomialSystem (I:=I) E)
  let C:=MvPolynomial.C (σ:=ContactVariable R U I) (R:=F[X])
  let g:=contactEliminationGenerator (I:=I) E
  have hg:g≠0:=contactEliminationGenerator_ne_zero E
  obtain ⟨r,hr⟩:=hDiv
  change g=q*r at hr
  have hr0:r≠0:=by intro h;apply hg;rw[hr,h,mul_zero]
  intro h
  have h1:(1:MvPolynomial (ContactVariable R U I) F[X])∈J⊔Ideal.span {C q}:=by
    change (1:MvPolynomial (ContactVariable R U I) F[X])∈Ideal.span (contactPolynomialSystem (I:=I) E)⊔Ideal.span {MvPolynomial.C q}
    rw[h];trivial
  obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.1 h1
  obtain ⟨v,hv⟩:=Ideal.mem_span_singleton.1 hb
  have hCg:C g∈J:=contactEliminationGenerator_mem E
  have hR:C r∈J:=by
    have he:C r=C r*a+v*C g:=by
      calc
        C r=C r*1:=by ring
        _=C r*a+v*C g:=by rw[←hab,hv,hr,map_mul];ring
    rw[he]
    exact J.add_mem (J.mul_mem_left _ ha) (J.mul_mem_left _ hCg)
  have hMem:r∈contactEliminationIdeal (I:=I) E:=hR
  have hD:g∣r:=(Submodule.IsPrincipal.mem_iff_generator_dvd _).1 hMem
  obtain ⟨s,hs⟩:=hD
  have hh:r*(q*s)=r*1:=by
    calc
      _=g*s:=by rw[hr];ring
      _=r:=hs.symm
      _=r*1:=by ring
  have hqs:q*s=1:=mul_left_cancel₀ hr0 hh
  exact hq (isUnit_iff_exists_inv.2 ⟨s,hqs⟩)

/-- Residue field is genuinely finite over the original coefficient field. -/
theorem contact_specialized_residue_finite [Finite R][Finite U][Finite I]
    (M:Ideal (MvPolynomial (ContactVariable R U I) F[X]))(hM:M.IsMaximal):
    letI:Field ((MvPolynomial (ContactVariable R U I) F[X])⧸M):=Ideal.Quotient.field M
    FiniteDimensional F ((MvPolynomial (ContactVariable R U I) F[X])⧸M):=by
  letI:M.IsMaximal:=hM
  letI:Field ((MvPolynomial (ContactVariable R U I) F[X])⧸M):=Ideal.Quotient.field M
  exact finite_of_finite_type_of_isJacobsonRing _ _

end
end R533.Actual
