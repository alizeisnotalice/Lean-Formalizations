module
public import R533.ActualContactSystem

@[expose] public section
namespace R533.Actual
open Polynomial MvPolynomial Set Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

variable {F R U I:Type*}[Field F][CharZero F][Fintype R][Fintype U][Fintype I]
  [DecidableEq R][DecidableEq U][DecidableEq I]

/-- The genuine generic contact fiber over F(T) is empty. We construct its
residue field if its ideal were proper, use Zariski's lemma for finite type,
then extend the true d/dT differential to that finite extension. -/
theorem actual_contact_generic_empty (E:ContactExpr F R (Option U)):
    contactGenericIdeal (contactPolynomialSystem (I:=I) E)=⊤:=by
  classical
  by_contra! h
  let S:=contactPolynomialSystem (I:=I) E
  obtain ⟨J,hJ,hZero⟩:=contact_generic_point_of_proper S h
  letI:J.IsMaximal:=hJ
  let K:= (MvPolynomial (ContactVariable R U I) (ContactBase F))⧸J
  letI:Field K:=Ideal.Quotient.field J
  letI:FiniteDimensional (ContactBase F) K:=contact_generic_residue_finite J hJ
  letI:Differential (ContactBase F):=contactBaseDifferential F
  letI:Differential K:=Differential.differentialFiniteDimensional (ContactBase F) K
  letI:DifferentialAlgebra (ContactBase F) K:=Differential.differentialAlgebraFiniteDimensional
  let ρ:F[X]→+*K:=(algebraMap (ContactBase F) K).comp (algebraMap F[X] (ContactBase F))
  let a:ContactVariable R U I→K:=fun j=>Ideal.Quotient.mk J (MvPolynomial.X j)
  have hEval(p:ContactPolyType F R U I):contactPolyEval ρ a p=
      Ideal.Quotient.mk J (MvPolynomial.map (algebraMap F[X] (ContactBase F)) p):=by
    induction p using MvPolynomial.induction_on with
    | C p=>rw[contactPolyEval_C,MvPolynomial.map_C];rfl
    | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
    | mul_X p j hp=>rw[map_mul,map_mul,map_mul,hp,contactPolyEval_X,MvPolynomial.map_X] <;> rfl
  have hP:∀p∈S,contactPolyEval ρ a p=0:=by
    intro p hp
    rw[hEval]
    exact hZero p hp
  obtain ⟨hInv,hCrit⟩:=(contactPolynomialSystem_iff E ρ a).1 hP
  have hconst(c:F):Differential.deriv ((ρ.comp Polynomial.C) c)=0:=by
    change Differential.deriv (algebraMap (ContactBase F) K (contactPoly F (Polynomial.C c)))=0
    rw[deriv_algebraMap,contactBaseDeriv_C F c,map_zero]
  have hT:Differential.deriv (ρ Polynomial.X)=1:=by
    change Differential.deriv (algebraMap (ContactBase F) K (contactPoly F Polynomial.X))=1
    rw[deriv_algebraMap,contactBaseDeriv_X F,map_one]
  have hZ:=actual_contact_derivative_zero (ρ.comp Polynomial.C) hconst E _ _ _ _ _ hCrit
  rw[hT] at hZ
  exact one_ne_zero hZ

theorem actual_contact_nonzero_eliminant (E:ContactExpr F R (Option U)):
    ∃p:F[X],p≠0∧MvPolynomial.C p∈Ideal.span (contactPolynomialSystem (I:=I) E):=
  contact_eliminant_from_top _ (actual_contact_generic_empty (I:=I) E)

end
end R533.Actual
