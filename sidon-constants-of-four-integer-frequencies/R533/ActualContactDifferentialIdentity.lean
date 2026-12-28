module
public import R533.ActualContactLaurentSyntax

@[expose] public section
namespace R533.Actual
open Finset
open scoped BigOperators
noncomputable section

variable {F R U I K:Type*}[Field F][Field K][Fintype R][Fintype U][Fintype I]
  [DecidableEq R][DecidableEq U]

def contactUnitValues (u:U→K)(z:K):Option U→K:=fun o=>o.elim z u

def contactEval (ι:F→+*K)(E:ContactExpr F R (Option U))(x:R→K)(u:U→K)(z:K):K:=
  E.eval ι x (contactUnitValues u z)

structure ActualContactCritical (ι:F→+*K)(E:ContactExpr F R (Option U))(x:R→K)(u:U→K)
    (z w:I→K)(T:K):Prop where
  unit_ne_zero:∀j,u j≠0
  contact_ne_zero:∀i,z i≠0
  contact_value:∀i,contactEval ι E x u (z i)=T
  contact_stationary:∀i,contactEval ι (E.eulerU none) x u (z i)=0
  real_stationary:∀j,∑i,w i*contactEval ι (E.partialR j) x u (z i)=0
  unit_stationary:∀j,∑i,w i*contactEval ι (E.eulerU (some j)) x u (z i)=0
  weight_sum:∑i,w i=1

/-- Exact differentiated contact system: all the true weighted polynomial
and logarithmic derivatives cancel, leaving dT=0. -/
theorem actual_contact_derivative_zero [Differential K]
    (ι:F→+*K)(hι:∀a,Differential.deriv (ι a)=0)(E:ContactExpr F R (Option U))
    (x:R→K)(u:U→K)(z w:I→K)(T:K)(h:ActualContactCritical ι E x u z w T):
    Differential.deriv T=0:=by
  have H(i:I):Differential.deriv T=
      (∑j,contactEval ι (E.partialR j) x u (z i)*Differential.deriv (x j))+
      (∑j,contactEval ι (E.eulerU (some j)) x u (z i)*(Differential.deriv (u j)/u j)):=by
    have HU:∀o,contactUnitValues u (z i) o≠0:=by
      intro o
      cases o with
      | none=>exact h.contact_ne_zero i
      | some j=>exact h.unit_ne_zero j
    have H:=ContactExpr.eval_derivative ι hι x (contactUnitValues u (z i)) HU E
    change Differential.deriv (contactEval ι E x u (z i))=_ at H
    rw[h.contact_value i] at H
    rw[Fintype.sum_option] at H
    change Differential.deriv T=_+(contactEval ι (E.eulerU none) x u (z i)*
      (Differential.deriv (z i)/z i)+∑j,contactEval ι (E.eulerU (some j)) x u (z i)*
        (Differential.deriv (u j)/u j)) at H
    rw[h.contact_stationary i,zero_mul,zero_add] at H
    exact H
  calc
    _=∑i,w i*Differential.deriv T:=by rw[←Finset.sum_mul,h.weight_sum,one_mul]
    _=∑i,w i*((∑j,contactEval ι (E.partialR j) x u (z i)*Differential.deriv (x j))+
      (∑j,contactEval ι (E.eulerU (some j)) x u (z i)*(Differential.deriv (u j)/u j))):=
      Finset.sum_congr rfl fun i _=>congrArg (w i*·) (H i)
    _=(∑j,(∑i,w i*contactEval ι (E.partialR j) x u (z i))*Differential.deriv (x j))+
      (∑j,(∑i,w i*contactEval ι (E.eulerU (some j)) x u (z i))*(Differential.deriv (u j)/u j)):=by
      simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      · rw[Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw[Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · rw[Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw[Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _=0:=by simp[h.real_stationary,h.unit_stationary]

end
end R533.Actual
