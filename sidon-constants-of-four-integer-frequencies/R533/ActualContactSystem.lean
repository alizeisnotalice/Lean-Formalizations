module
public import R533.ActualContactPolynomialSyntax

@[expose] public section
namespace R533.Actual
open Polynomial MvPolynomial Finset Set
open scoped BigOperators
noncomputable section

variable {F R U I K:Type*}[Field F][Field K][Fintype R][Fintype U][Fintype I]
  [DecidableEq R][DecidableEq U][DecidableEq I]

def contactValueEquation (E:ContactExpr F R (Option U))(i:I):ContactPolyType F R U I:=
  contactExprPolynomial i E-MvPolynomial.C Polynomial.X

def contactStationaryEquation (E:ContactExpr F R (Option U))(i:I):ContactPolyType F R U I:=
  contactExprPolynomial i (E.eulerU none)

def contactRealGradientEquation (E:ContactExpr F R (Option U))(j:R):ContactPolyType F R U I:=
  ∑i,MvPolynomial.X (contactWeightVar i)*contactExprPolynomial i (E.partialR j)

def contactUnitGradientEquation (E:ContactExpr F R (Option U))(j:U):ContactPolyType F R U I:=
  ∑i,MvPolynomial.X (contactWeightVar i)*contactExprPolynomial i (E.eulerU (some j))

def contactWeightEquation : ContactPolyType F R U I:=
  (∑i:I,MvPolynomial.X (contactWeightVar i))-1

def contactPolynomialSystem (E:ContactExpr F R (Option U)):Set (ContactPolyType F R U I):=
  {contactInvEquation,contactWeightEquation} ∪
    Set.range (contactValueEquation (I:=I) E) ∪
    Set.range (contactStationaryEquation (I:=I) E) ∪
    Set.range (contactRealGradientEquation (I:=I) E) ∪
    Set.range (contactUnitGradientEquation (I:=I) E)

theorem contactPolyEval_C (ρ:F[X]→+*K)(a:ContactVariable R U I→K)(p:F[X]):
    contactPolyEval ρ a (MvPolynomial.C p)=ρ p:=by simp[contactPolyEval]

theorem contactPolynomialSystem_iff (E:ContactExpr F R (Option U))(ρ:F[X]→+*K)
    (a:ContactVariable R U I→K):
    (∀p∈contactPolynomialSystem E,contactPolyEval ρ a p=0)↔
      contactPolyEval ρ a (contactInvEquation (F:=F) (R:=R) (U:=U) (I:=I))=0∧
      ActualContactCritical (ρ.comp Polynomial.C) E
        (contactAssignmentReal a) (contactAssignmentUnit a) (contactAssignmentZ a) (contactAssignmentWeight a)
        (ρ Polynomial.X):=by
  have hV(h:contactPolyEval ρ a (contactInvEquation (F:=F) (R:=R) (U:=U) (I:=I))=0)(i:I):
      contactPolyEval ρ a (contactValueEquation E i)=
        contactEval (ρ.comp Polynomial.C) E (contactAssignmentReal a) (contactAssignmentUnit a) (contactAssignmentZ a i)-ρ Polynomial.X:=by
      unfold contactValueEquation
      rw[map_sub,contactPolyEval_C,contactExprPolynomial_eval ρ a h]
  have hR(h:contactPolyEval ρ a (contactInvEquation (F:=F) (R:=R) (U:=U) (I:=I))=0)(j:R):
      contactPolyEval ρ a (contactRealGradientEquation E j)=
        ∑i,contactAssignmentWeight a i*contactEval (ρ.comp Polynomial.C) (E.partialR j)
          (contactAssignmentReal a) (contactAssignmentUnit a) (contactAssignmentZ a i):=by
      unfold contactRealGradientEquation
      rw[map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw[map_mul,contactPolyEval_X,contactExprPolynomial_eval ρ a h]
      rfl
  have hU(h:contactPolyEval ρ a (contactInvEquation (F:=F) (R:=R) (U:=U) (I:=I))=0)(j:U):
      contactPolyEval ρ a (contactUnitGradientEquation E j)=
        ∑i,contactAssignmentWeight a i*contactEval (ρ.comp Polynomial.C) (E.eulerU (some j))
          (contactAssignmentReal a) (contactAssignmentUnit a) (contactAssignmentZ a i):=by
      unfold contactUnitGradientEquation
      rw[map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw[map_mul,contactPolyEval_X,contactExprPolynomial_eval ρ a h]
      rfl
  have hW:contactPolyEval ρ a (contactWeightEquation (F:=F) (R:=R) (U:=U) (I:=I))=
      (∑i,contactAssignmentWeight a i)-1:=by
    unfold contactWeightEquation
    rw[map_sub,map_sum,map_one]
    simp only[contactPolyEval_X,contactAssignmentWeight]
  constructor
  · intro h
    have hInv:contactPolyEval ρ a (contactInvEquation (F:=F) (R:=R) (U:=U) (I:=I))=0:=
      h _ (by unfold contactPolynomialSystem; simp)
    have hW0:contactPolyEval ρ a (contactWeightEquation (F:=F) (R:=R) (U:=U) (I:=I))=0:=
      h _ (by unfold contactPolynomialSystem; simp)
    refine ⟨hInv,⟨fun j=>contactInvEquation_nonzero ρ a hInv (Sum.inl j),
      fun i=>contactInvEquation_nonzero ρ a hInv (Sum.inr i),?_,?_,?_,?_,?_⟩⟩
    · intro i
      have H:=h (contactValueEquation E i) (by unfold contactPolynomialSystem; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i,rfl⟩))))
      rw[hV hInv i] at H
      exact sub_eq_zero.mp H
    · intro i
      have H:=h (contactStationaryEquation E i) (by unfold contactPolynomialSystem; exact Or.inl (Or.inl (Or.inr ⟨i,rfl⟩)))
      unfold contactStationaryEquation at H
      rw[contactExprPolynomial_eval ρ a hInv] at H
      exact H
    · intro j
      have H:=h (contactRealGradientEquation E j) (by unfold contactPolynomialSystem; exact Or.inl (Or.inr ⟨j,rfl⟩))
      rwa[hR hInv j] at H
    · intro j
      have H:=h (contactUnitGradientEquation E j) (by unfold contactPolynomialSystem; exact Or.inr ⟨j,rfl⟩)
      rwa[hU hInv j] at H
    · rw[hW] at hW0
      exact sub_eq_zero.mp hW0
  · rintro ⟨hInv,h⟩ p hp
    unfold contactPolynomialSystem at hp
    rcases hp with ((((hp|hp)|hp)|hp)|hp)
    · rcases hp with hp|hp
      · subst p;exact hInv
      · have he:p=(contactWeightEquation (F:=F) (R:=R) (U:=U) (I:=I)):=hp
        subst p
        rw[hW,h.weight_sum,sub_self]
    · obtain ⟨i,rfl⟩:=hp
      rw[hV hInv i,h.contact_value i,sub_self]
    · obtain ⟨i,rfl⟩:=hp
      unfold contactStationaryEquation
      rw[contactExprPolynomial_eval ρ a hInv,h.contact_stationary i]
    · obtain ⟨j,rfl⟩:=hp
      rw[hR hInv j,h.real_stationary j]
    · obtain ⟨j,rfl⟩:=hp
      rw[hU hInv j,h.unit_stationary j]

end
end R533.Actual
