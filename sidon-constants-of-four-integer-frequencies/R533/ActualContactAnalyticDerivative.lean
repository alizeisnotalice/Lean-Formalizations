module
public import R533.ActualContactExtension
public import R533.ActualCirclePhases
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

namespace ContactExpr
variable {F R U:Type*}[Field F][Fintype R][Fintype U][DecidableEq R][DecidableEq U]

/-- Ordinary real-line differentiation of the same symbolic Laurent
polynomial, allowing arbitrary differentiable real weights and rotating
unit phases. -/
theorem eval_hasDerivAt (ι:F→+*ℂ)(x:R→ℝ→ℂ)(u:U→ℝ→ℂ)
    (x' : R→ℂ)(u' : U→ℂ)(t:ℝ)
    (hx:∀j,HasDerivAt (x j) (x' j) t)
    (hu:∀j,HasDerivAt (u j) (u' j*u j t) t)
    (hn:∀j,u j t≠0)(p:ContactExpr F R U):
    HasDerivAt (fun s=>eval ι (fun j=>x j s) (fun j=>u j s) p)
      ((∑j,eval ι (fun j=>x j t) (fun j=>u j t) (partialR j p)*x' j)+
       (∑j,eval ι (fun j=>x j t) (fun j=>u j t) (eulerU j p)*u' j)) t :=by
  let X:=fun j=>x j t
  let V:=fun j=>u j t
  induction p with
  | const a=>simpa[eval,partialR,eulerU] using (hasDerivAt_const t (ι a))
  | realVar i=>
    have H(j:R):ι (if j=i then 1 else 0)*x' j=if j=i then x' i else 0:=by split_ifs with h <;> simp[h]
    simpa[eval,partialR,eulerU,H,Finset.sum_ite_eq'] using hx i
  | unitVar i=>
    have H(j:U):eval ι X V (if j=i then .unitVar i else .const 0)*u' j=
        if j=i then u' i*u i t else 0:=by split_ifs with h <;> simp[eval,h,V,mul_comm]
    change HasDerivAt (u i) ((∑j,eval ι X V (partialR j (.unitVar i))*x' j)+
      (∑j,eval ι X V (eulerU j (.unitVar i))*u' j)) t
    simp[partialR,eulerU,eval,H,Finset.sum_ite_eq']
    exact hu i
  | invVar i=>
    have H(j:U):eval ι X V (if j=i then .mul (.const (-1)) (.invVar i) else .const 0)*u' j=
        if j=i then -((u' i*u i t)/(u i t)^2) else 0:=by
      split_ifs with h
      · subst j
        simp[eval,V]
        field_simp [hn i] <;> ring
      · simp[eval]
    change HasDerivAt (fun s=>(u i s)⁻¹) ((∑j,eval ι X V (partialR j (.invVar i))*x' j)+
      (∑j,eval ι X V (eulerU j (.invVar i))*u' j)) t
    simp only[partialR,eulerU,eval,map_zero,zero_mul,Finset.sum_const_zero,zero_add]
    -- reduce via H instead of reasoning about an inverse phase directly
    have hJ:= (hu i).inv (hn i)
    convert hJ using 1
    simp_rw[H]
    simp [neg_div]
  | add p q hp hq=>
    convert hp.add hq using 1
    · rfl
    simp only[eval,partialR,eulerU,add_mul,Finset.sum_add_distrib]
    ring
  | mul p q hp hq=>
    change HasDerivAt (fun s=>eval ι (fun j=>x j s) (fun j=>u j s) p*
        eval ι (fun j=>x j s) (fun j=>u j s) q) _ t
    convert hp.mul hq using 1
    simp only[eval,partialR,eulerU,add_mul,Finset.sum_add_distrib]
    -- factor each sum using the common scalar at the current point
    have hR1:(∑j,eval ι X V (partialR j p)*eval ι X V q*x' j)=
      eval ι X V q*(∑j,eval ι X V (partialR j p)*x' j):=by
      rw[Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
    have hR2:(∑j,eval ι X V p*eval ι X V (partialR j q)*x' j)=
      eval ι X V p*(∑j,eval ι X V (partialR j q)*x' j):=by
      rw[Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
    have hU1:(∑j,eval ι X V (eulerU j p)*eval ι X V q*u' j)=
      eval ι X V q*(∑j,eval ι X V (eulerU j p)*u' j):=by
      rw[Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
    have hU2:(∑j,eval ι X V p*eval ι X V (eulerU j q)*u' j)=
      eval ι X V p*(∑j,eval ι X V (eulerU j q)*u' j):=by
      rw[Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
    change (∑j,eval ι X V (partialR j p)*eval ι X V q*x' j)+
      (∑j,eval ι X V p*eval ι X V (partialR j q)*x' j)+
      ((∑j,eval ι X V (eulerU j p)*eval ι X V q*u' j)+
      (∑j,eval ι X V p*eval ι X V (eulerU j q)*u' j))=_
    rw[hR1,hR2,hU1,hU2]
    ring

end ContactExpr
end
end R533.Actual
