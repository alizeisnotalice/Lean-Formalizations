module
public import R533.ActualContactLocalization

@[expose] public section
namespace R533.Actual
open Finset
open scoped BigOperators
noncomputable section

/-- Finite exact Laurent expressions: real parameters have ordinary polynomial
powers and invertible parameters have both a variable and its inverse. -/
inductive ContactExpr (F R U:Type*)
  | const : F→ContactExpr F R U
  | realVar : R→ContactExpr F R U
  | unitVar : U→ContactExpr F R U
  | invVar : U→ContactExpr F R U
  | add : ContactExpr F R U→ContactExpr F R U→ContactExpr F R U
  | mul : ContactExpr F R U→ContactExpr F R U→ContactExpr F R U

namespace ContactExpr
variable {F R U:Type*}

def eval {K:Type*}[Field F][Field K](ι:F→+*K)(x:R→K)(u:U→K):ContactExpr F R U→K
  | .const a=>ι a
  | .realVar i=>x i
  | .unitVar i=>u i
  | .invVar i=>(u i)⁻¹
  | .add p q=>eval ι x u p+eval ι x u q
  | .mul p q=>eval ι x u p*eval ι x u q

def partialR [Field F][DecidableEq R](j:R):ContactExpr F R U→ContactExpr F R U
  | .const _=>.const 0
  | .realVar i=>.const (if j=i then 1 else 0)
  | .unitVar _=>.const 0
  | .invVar _=>.const 0
  | .add p q=>.add (partialR j p) (partialR j q)
  | .mul p q=>.add (.mul (partialR j p) q) (.mul p (partialR j q))

def eulerU [Field F][DecidableEq U](j:U):ContactExpr F R U→ContactExpr F R U
  | .const _=>.const 0
  | .realVar _=>.const 0
  | .unitVar i=>if j=i then .unitVar i else .const 0
  | .invVar i=>if j=i then .mul (.const (-1)) (.invVar i) else .const 0
  | .add p q=>.add (eulerU j p) (eulerU j q)
  | .mul p q=>.add (.mul (eulerU j p) q) (.mul p (eulerU j q))

theorem eval_derivative {K:Type*}[Field F][Field K][Fintype R][Fintype U]
    [DecidableEq R][DecidableEq U][Differential K]
    (ι:F→+*K)(hι:∀a,Differential.deriv (ι a)=0)(x:R→K)(u:U→K)(hu:∀j,u j≠0)
    (p:ContactExpr F R U):
    Differential.deriv (eval ι x u p)=
      (∑j,eval ι x u (partialR j p)*Differential.deriv (x j))+
      (∑j,eval ι x u (eulerU j p)*(Differential.deriv (u j)/(u j))) :=by
  induction p with
  | const a=>simp[eval,partialR,eulerU,hι]
  | realVar i=>
    simp only[eval,partialR,eulerU,map_zero,zero_mul,Finset.sum_const_zero,add_zero]
    have H(j:R):ι (if j=i then 1 else 0)*Differential.deriv (x j)=
      if j=i then Differential.deriv (x i) else 0:=by split_ifs with h <;> simp[h]
    simp_rw[H,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  | unitVar i=>
    simp only[eval,partialR,eulerU,map_zero,zero_mul,Finset.sum_const_zero,zero_add]
    have H(j:U):eval ι x u (if j=i then .unitVar i else .const 0)*(Differential.deriv (u j)/u j)=
      if j=i then Differential.deriv (u i) else 0:=by
        split_ifs with h
        · subst j
          simp only[eval]
          field_simp [hu i]
        · simp[eval]
    simp_rw[H,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  | invVar i=>
    simp only[eval,partialR,eulerU,map_zero,zero_mul,Finset.sum_const_zero,zero_add]
    have H(j:U):eval ι x u (if j=i then .mul (.const (-1)) (.invVar i) else .const 0)*
        (Differential.deriv (u j)/u j)=
        if j=i then -(u i)⁻¹^2*Differential.deriv (u i) else 0:=by
      split_ifs with h
      · subst j
        simp only[eval,map_neg,map_one,neg_one_mul]
        field_simp [hu i] <;> ring
      · simp[eval]
    simp_rw[H,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw[Derivation.leibniz_inv,smul_eq_mul]
  | add p q hp hq=>
    simp only[eval,partialR,eulerU,map_add, hp,hq,add_mul,Finset.sum_add_distrib]
    ring
  | mul p q hp hq=>
    simp only[eval,partialR,eulerU,Derivation.leibniz,smul_eq_mul,hp,hq,add_mul,Finset.sum_add_distrib]
    have hR1:(∑j,eval ι x u (partialR j p)*eval ι x u q*Differential.deriv (x j))=
      eval ι x u q*(∑j,eval ι x u (partialR j p)*Differential.deriv (x j)):=by
      rw[Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    have hR2:(∑j,eval ι x u p*eval ι x u (partialR j q)*Differential.deriv (x j))=
      eval ι x u p*(∑j,eval ι x u (partialR j q)*Differential.deriv (x j)):=by
      rw[Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    have hU1:(∑j,eval ι x u (eulerU j p)*eval ι x u q*(Differential.deriv (u j)/u j))=
      eval ι x u q*(∑j,eval ι x u (eulerU j p)*(Differential.deriv (u j)/u j)):=by
      rw[Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    have hU2:(∑j,eval ι x u p*eval ι x u (eulerU j q)*(Differential.deriv (u j)/u j))=
      eval ι x u p*(∑j,eval ι x u (eulerU j q)*(Differential.deriv (u j)/u j)):=by
      rw[Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    rw[hR1,hR2,hU1,hU2]
    ring
end ContactExpr

end
end R533.Actual
