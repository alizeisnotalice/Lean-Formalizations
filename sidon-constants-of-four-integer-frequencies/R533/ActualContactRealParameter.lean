module
public import R533.ActualContactCompactVariation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
namespace R533.Actual
open Complex Finset Set Real Filter
open scoped BigOperators ComplexConjugate
noncomputable section

namespace ContactExpr
theorem eval_continuousOn {F R U X:Type*}[Field F][TopologicalSpace X]
    (ι:F→+*ℂ)(x:R→X→ℂ)(u:U→X→ℂ){S:Set X}
    (hx:∀j,ContinuousOn (x j) S)(hu:∀j,ContinuousOn (u j) S)
    (hn:∀j,∀z∈S,u j z≠0)(p:ContactExpr F R U):
    ContinuousOn (fun z=>eval ι (fun j=>x j z) (fun j=>u j z) p) S:=by
  induction p with
  | const a=>exact continuousOn_const
  | realVar i=>exact hx i
  | unitVar i=>exact hu i
  | invVar i=>exact (hu i).inv₀ (hn i)
  | add p q hp hq=>exact hp.add hq
  | mul p q hp hq=>exact hp.mul hq
end ContactExpr

theorem contact_hasDerivAt_cis_affine (a b t:ℝ):
    HasDerivAt (fun s=>cis (a+s*b)) ((b:ℂ)*Complex.I*cis (a+t*b)) t:=by
  have h:HasDerivAt (fun s:ℝ=>a+s*b) b t:=by
    convert (hasDerivAt_const t a).add ((hasDerivAt_id t).mul_const b) using 1 <;> first | rfl | simp
  have hh:=h.ofReal_comp.mul_const Complex.I
  have H:=hh.cexp
  unfold cis
  simp only[Circle.coe_exp]
  convert H using 1
  ring

abbrev FourContactParam:=Fin 3 ⊕ Fin 2→ℝ

def contactX (p:FourContactParam):Fin 3→ℝ:=fun j=>p (.inl j)
def contactU (p:FourContactParam):Fin 2→ℂ:=fun j=>cis (p (.inr j))
def contactComplexValue (E:FourContactExpr)(p:FourContactParam)(z:ℂ):ℂ:=
  contactEval (Rat.castHom ℂ) E (fun j=>(contactX p j:ℂ)) (contactU p) z
def contactComplexGradient (E:FourContactExpr)(p:FourContactParam)(z:ℂ):Fin 3 ⊕ Fin 2→ℂ:=
  Sum.elim (fun j=>contactComplexValue (E.partialR j) p z)
    (fun j=>contactComplexValue (E.eulerU (some j)) p z*Complex.I)
def contactRealValue (E:FourContactExpr)(p:FourContactParam)(z:ℂ):ℝ:=
  (contactComplexValue E p z).re
def contactRealGradient (E:FourContactExpr)(p:FourContactParam)(z:ℂ):FourContactParam:=
  fun j=>(contactComplexGradient E p z j).re

theorem contactComplex_directional_derivative (E:FourContactExpr)(p v:FourContactParam)(t:ℝ){z:ℂ}(hz:z≠0):
    HasDerivAt (fun s=>contactComplexValue E (p+s•v) z)
      (∑j,contactComplexGradient E (p+t•v) z j*(v j:ℂ)) t:=by
  let x:Fin 3→ℝ→ℂ:=fun j s=>(p (.inl j)+s*v (.inl j):ℝ)
  let u:Option (Fin 2)→ℝ→ℂ:=fun o=>o.elim (fun _=>z) (fun j s=>cis (p (.inr j)+s*v (.inr j)))
  let xd:Fin 3→ℂ:=fun j=>(v (.inl j):ℂ)
  let ud:Option (Fin 2)→ℂ:=fun o=>o.elim 0 (fun j=>(v (.inr j):ℂ)*Complex.I)
  have hx(j:Fin 3):HasDerivAt (x j) (xd j) t:=by
    have h:HasDerivAt (fun s:ℝ=>p (.inl j)+s*v (.inl j)) (v (.inl j)) t:=by
      convert (hasDerivAt_const t (p (.inl j))).add ((hasDerivAt_id t).mul_const (v (.inl j))) using 1 <;> first | rfl | simp
    exact h.ofReal_comp
  have hu(j:Option (Fin 2)):HasDerivAt (u j) (ud j*u j t) t:=by
    cases j with
    | none=>simpa[u,ud] using hasDerivAt_const t z
    | some j=>exact contact_hasDerivAt_cis_affine _ _ _
  have hn(j:Option (Fin 2)):u j t≠0:=by
    cases j with
    | none=>exact hz
    | some j=>
      have h:=cis_norm (p (.inr j)+t*v (.inr j))
      intro hh
      change cis _=0 at hh
      simp [hh] at h
  have H:=ContactExpr.eval_hasDerivAt (Rat.castHom ℂ) x u xd ud t hx hu hn E
  convert H using 1
  · funext s
    unfold contactComplexValue contactEval contactX contactU x
    congr 1
    funext o;cases o <;> rfl
  · rw[Fintype.sum_sum_type,Fintype.sum_option]
    simp only[contactComplexGradient,Sum.elim_inl,Sum.elim_inr,ud,Option.elim_none,Option.elim_some,zero_mul,mul_zero,zero_add]
    have hX:(fun j=>x j t)=(fun j=>(contactX (p+t•v) j:ℂ)):=by
      funext j
      simp[x,contactX,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hU:(fun o=>u o t)=contactUnitValues (contactU (p+t•v)) z:=by
      funext o
      cases o <;> simp[u,contactUnitValues,contactU,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw[hX,hU]
    unfold contactComplexValue contactEval xd
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem contactReal_directional_derivative (E:FourContactExpr)(p v:FourContactParam)(t:ℝ){z:ℂ}(hz:z≠0):
    HasDerivAt (fun s=>contactRealValue E (p+s•v) z)
      (∑j,contactRealGradient E (p+t•v) z j*v j) t:=by
  have H:=contactComplex_directional_derivative E p v t hz
  have h:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt t H
  simpa only[Function.comp_apply,Complex.reCLM_apply,contactRealValue,contactRealGradient,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using! h

theorem contactComplexValue_continuousOn (E:FourContactExpr)(p v:FourContactParam):
    ContinuousOn (fun a:ℝ × ℂ=>contactComplexValue E (p+a.1•v) a.2) (univ ×ˢ unitCircle):=by
  let x:Fin 3→(ℝ × ℂ)→ℂ:=fun j a=>(p (.inl j)+a.1*v (.inl j):ℝ)
  let u:Option (Fin 2)→(ℝ × ℂ)→ℂ:=fun o=>o.elim Prod.snd (fun j a=>cis (p (.inr j)+a.1*v (.inr j)))
  have hEq:(fun a:ℝ × ℂ=>contactComplexValue E (p+a.1•v) a.2)=
      (fun a:ℝ × ℂ=>ContactExpr.eval (Rat.castHom ℂ) (fun j=>x j a) (fun j=>u j a) E):=by
    funext a
    unfold contactComplexValue contactEval
    congr 1
    funext o;cases o <;> rfl
  rw[hEq]
  apply ContactExpr.eval_continuousOn (Rat.castHom ℂ) x u
  · intro j
    exact (Complex.continuous_ofReal.comp (continuous_const.add (continuous_fst.mul continuous_const))).continuousOn
  · intro o
    cases o with
    | none=>exact continuous_snd.continuousOn
    | some j=>
      have hc:Continuous cis:=by unfold cis;exact continuous_subtype_val.comp Circle.exp.continuous
      exact (hc.comp (continuous_const.add (continuous_fst.mul continuous_const))).continuousOn
  · intro o a ha
    cases o with
    | none=>intro h;have hh:‖a.2‖=1:=ha.2;change a.2=0 at h;simp[h] at hh
    | some j=>intro h;have hh:=cis_norm (p (.inr j)+a.1*v (.inr j));simp[u] at h;simp[h] at hh

end
end R533.Actual
