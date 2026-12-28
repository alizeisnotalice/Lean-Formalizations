module
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
namespace R533.Actual
open Polynomial
noncomputable section

variable (F:Type*) [Field F]

abbrev ContactBase := FractionRing F[X]

def contactPoly (p:F[X]):ContactBase F:=algebraMap F[X] (ContactBase F) p

def contactDerivRep (p q:F[X]):ContactBase F:=
  (contactPoly F p.derivative*contactPoly F q-contactPoly F p*contactPoly F q.derivative)/(contactPoly F q)^2

theorem contactPoly_injective:Function.Injective (contactPoly F):=IsFractionRing.injective _ _

theorem contactPoly_ne_zero {p:F[X]}(hp:p≠0):contactPoly F p≠0:=
  fun h=>hp ((contactPoly_injective F) (h.trans (by simp[contactPoly])))

theorem contactDerivRep_wellDefined {p q r s:F[X]}(hq:q≠0)(hs:s≠0)
    (he:contactPoly F p/contactPoly F q=contactPoly F r/contactPoly F s):
    contactDerivRep F p q=contactDerivRep F r s:=by
  have hq':=contactPoly_ne_zero F hq
  have hs':=contactPoly_ne_zero F hs
  have hCross:contactPoly F p*contactPoly F s=contactPoly F r*contactPoly F q:=
    (div_eq_div_iff hq' hs').1 he
  have hCross':p*s=r*q:=(contactPoly_injective F) (by
    unfold contactPoly at *
    simpa only[map_mul] using hCross)
  have hDiff:=congrArg (fun p:F[X]=>contactPoly F p.derivative) hCross'
  rw[Polynomial.derivative_mul,Polynomial.derivative_mul] at hDiff
  unfold contactPoly at hDiff
  simp only[map_add,map_mul] at hDiff
  change contactPoly F p.derivative*contactPoly F s+contactPoly F p*contactPoly F s.derivative=
    contactPoly F r.derivative*contactPoly F q+contactPoly F r*contactPoly F q.derivative at hDiff
  unfold contactDerivRep
  field_simp
  linear_combination contactPoly F q*contactPoly F s*hDiff-
    (contactPoly F s*contactPoly F q.derivative+contactPoly F q*contactPoly F s.derivative)*hCross

def contactFractionP (z:ContactBase F):F[X]:=(IsFractionRing.div_surjective F[X] z).choose

def contactFractionQ (z:ContactBase F):F[X]:=(IsFractionRing.div_surjective F[X] z).choose_spec.choose

theorem contactFraction_spec (z:ContactBase F):
    contactFractionQ F z≠0∧contactPoly F (contactFractionP F z)/contactPoly F (contactFractionQ F z)=z:=by
  have h:=(IsFractionRing.div_surjective F[X] z).choose_spec.choose_spec
  exact ⟨nonZeroDivisors.ne_zero h.1,h.2⟩

def contactBaseDerivFun (z:ContactBase F):ContactBase F:=
  contactDerivRep F (contactFractionP F z) (contactFractionQ F z)

theorem contactBaseDerivFun_div (p q:F[X])(hq:q≠0):
    contactBaseDerivFun F (contactPoly F p/contactPoly F q)=contactDerivRep F p q:=by
  unfold contactBaseDerivFun
  exact contactDerivRep_wellDefined F (contactFraction_spec F _).1 hq (contactFraction_spec F _).2

theorem contactBaseDerivFun_poly (p:F[X]):
    contactBaseDerivFun F (contactPoly F p)=contactPoly F p.derivative:=by
  have he:contactPoly F p=contactPoly F p/contactPoly F 1:=by simp[contactPoly]
  rw[he,contactBaseDerivFun_div F p 1 one_ne_zero,contactDerivRep]
  simp[contactPoly]

theorem contactBaseDerivFun_add (x y:ContactBase F):
    contactBaseDerivFun F (x+y)=contactBaseDerivFun F x+contactBaseDerivFun F y:=by
  obtain ⟨p,q,hq,hx⟩:=IsFractionRing.div_surjective F[X] x
  obtain ⟨r,s,hs,hy⟩:=IsFractionRing.div_surjective F[X] y
  change contactPoly F p/contactPoly F q=x at hx
  change contactPoly F r/contactPoly F s=y at hy
  have hq0:=nonZeroDivisors.ne_zero hq
  have hs0:=nonZeroDivisors.ne_zero hs
  have hq':=contactPoly_ne_zero F hq0
  have hs':=contactPoly_ne_zero F hs0
  rw[←hx,←hy,contactBaseDerivFun_div F p q hq0,contactBaseDerivFun_div F r s hs0]
  have he:contactPoly F p/contactPoly F q+contactPoly F r/contactPoly F s=
    contactPoly F (p*s+r*q)/contactPoly F (q*s):=by
    unfold contactPoly
    simp only[map_add,map_mul]
    change contactPoly F p/contactPoly F q+contactPoly F r/contactPoly F s=
      (contactPoly F p*contactPoly F s+contactPoly F r*contactPoly F q)/(contactPoly F q*contactPoly F s)
    field_simp <;> ring
  rw[he,contactBaseDerivFun_div F _ _ (mul_ne_zero hq0 hs0)]
  unfold contactDerivRep
  simp only[Polynomial.derivative_add,Polynomial.derivative_mul]
  unfold contactPoly
  simp only[map_add,map_mul]
  change (((contactPoly F p.derivative*contactPoly F s+contactPoly F p*contactPoly F s.derivative+
      (contactPoly F r.derivative*contactPoly F q+contactPoly F r*contactPoly F q.derivative))*
      (contactPoly F q*contactPoly F s)-(contactPoly F p*contactPoly F s+contactPoly F r*contactPoly F q)*
      (contactPoly F q.derivative*contactPoly F s+contactPoly F q*contactPoly F s.derivative))/
      (contactPoly F q*contactPoly F s)^2)=_
  unfold contactPoly at *
  field_simp [hq',hs'] <;> ring

theorem contactBaseDerivFun_mul (x y:ContactBase F):
    contactBaseDerivFun F (x*y)=x*contactBaseDerivFun F y+y*contactBaseDerivFun F x:=by
  obtain ⟨p,q,hq,hx⟩:=IsFractionRing.div_surjective F[X] x
  obtain ⟨r,s,hs,hy⟩:=IsFractionRing.div_surjective F[X] y
  change contactPoly F p/contactPoly F q=x at hx
  change contactPoly F r/contactPoly F s=y at hy
  have hq0:=nonZeroDivisors.ne_zero hq
  have hs0:=nonZeroDivisors.ne_zero hs
  have hq':=contactPoly_ne_zero F hq0
  have hs':=contactPoly_ne_zero F hs0
  rw[←hx,←hy,contactBaseDerivFun_div F p q hq0,contactBaseDerivFun_div F r s hs0]
  have he:contactPoly F p/contactPoly F q*(contactPoly F r/contactPoly F s)=
    contactPoly F (p*r)/contactPoly F (q*s):=by
    unfold contactPoly
    simp only[map_mul]
    ring
  rw[he,contactBaseDerivFun_div F _ _ (mul_ne_zero hq0 hs0)]
  unfold contactDerivRep
  simp only[Polynomial.derivative_mul]
  unfold contactPoly
  simp only[map_add,map_mul]
  change (((contactPoly F p.derivative*contactPoly F r+contactPoly F p*contactPoly F r.derivative)*
      (contactPoly F q*contactPoly F s)-(contactPoly F p*contactPoly F r)*
      (contactPoly F q.derivative*contactPoly F s+contactPoly F q*contactPoly F s.derivative))/
      (contactPoly F q*contactPoly F s)^2)=_
  unfold contactPoly at *
  field_simp [hq',hs'] <;> ring

def differentialOfFunction {K:Type*}[CommRing K](d:K→K)
    (h0:d 0=0)(h1:d 1=0)(hAdd:∀x y,d (x+y)=d x+d y)
    (hMul:∀x y,d (x*y)=x*d y+y*d x):Differential K where
  deriv:={
    toLinearMap:=({toFun:=d, map_zero':=h0, map_add':=hAdd}:K →+ K).toIntLinearMap
    map_one_eq_zero':=h1
    leibniz':=hMul }

@[instance_reducible] def contactBaseDifferential:Differential (ContactBase F):=
  differentialOfFunction (contactBaseDerivFun F)
    (by simpa[contactPoly] using contactBaseDerivFun_poly F (0:F[X]))
    (by simpa[contactPoly] using contactBaseDerivFun_poly F (1:F[X]))
    (contactBaseDerivFun_add F) (contactBaseDerivFun_mul F)

theorem contactBaseDeriv_X:
    letI := contactBaseDifferential F
    Differential.deriv (contactPoly F X)=1:=by
  change contactBaseDerivFun F (contactPoly F X)=1
  rw[contactBaseDerivFun_poly,Polynomial.derivative_X]
  simp[contactPoly]

theorem contactBaseDeriv_C (a:F):
    letI := contactBaseDifferential F
    Differential.deriv (contactPoly F (C a))=0:=by
  change contactBaseDerivFun F (contactPoly F (C a))=0
  rw[contactBaseDerivFun_poly,Polynomial.derivative_C]
  simp[contactPoly]

end
end R533.Actual
