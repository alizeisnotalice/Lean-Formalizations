module
public import R533.ActualContactCaratheodory
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
namespace R533.Actual
open Complex Finset Set Real Filter Polynomial
open scoped BigOperators ComplexConjugate Topology
noncomputable section

theorem contactComplex_realValue (n:Fin 4→ℤ)(p:FourContactParam){z:ℂ}(hz:‖z‖=1):
    contactComplexValue (fourContactE n) p z=(contactRealValue (fourContactE n) p z:ℂ):=by
  unfold contactComplexValue
  rw[fourContactE_actual n (contactX p) (contactU p) z (fun j=>cis_norm _) hz,fourContact_real_eq n p hz]

theorem contactComplexGradient_real (n:Fin 4→ℤ)(p:FourContactParam){z:ℂ}(hz:‖z‖=1)(j:Fin 3 ⊕ Fin 2):
    contactComplexGradient (fourContactE n) p z j=(contactRealGradient (fourContactE n) p z j:ℂ):=by
  let E:=fourContactE n
  let v:FourContactParam:=Pi.single j 1
  have hz0:z≠0:=by intro hh;simp[hh] at hz
  have H:=contactComplex_directional_derivative E p v 0 hz0
  have hR:=(contactReal_directional_derivative E p v 0 hz0).ofReal_comp
  have hfun:(fun s:ℝ=>(contactRealValue E (p+s•v) z:ℂ))=(fun s=>contactComplexValue E (p+s•v) z):=
    funext fun s=>(contactComplex_realValue n _ hz).symm
  rw[hfun] at hR
  have h:=H.unique hR
  simp only[zero_smul,add_zero,v,Pi.single_apply] at h
  simp only[apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact h

theorem contactCircle_derivative (E:FourContactExpr)(p:FourContactParam){z:ℂ}(hz:z≠0):
    HasDerivAt (fun t=>contactComplexValue E p (cis t*z))
      (contactComplexValue (E.eulerU none) p z*Complex.I) 0:=by
  let x:Fin 3→ℝ→ℂ:=fun j _=>(contactX p j:ℂ)
  let u:Option (Fin 2)→ℝ→ℂ:=fun o=>o.elim (fun t=>cis t*z) (fun j _=>contactU p j)
  let ud:Option (Fin 2)→ℂ:=fun o=>o.elim Complex.I (fun _=>0)
  have hx(j:Fin 3):HasDerivAt (x j) 0 0:=hasDerivAt_const _ _
  have hu(j:Option (Fin 2)):HasDerivAt (u j) (ud j*u j 0) 0:=by
    cases j with
    | none=>
      have h:= (contact_hasDerivAt_cis_affine 0 1 0).mul_const z
      simpa[u,ud,cis_zero] using h
    | some j=>simpa[u,ud] using hasDerivAt_const (0:ℝ) (contactU p j)
  have hn(j:Option (Fin 2)):u j 0≠0:=by
    cases j with
    | none=>simpa[u,cis_zero] using hz
    | some j=>
      have H:=cis_norm (p (.inr j))
      intro hh
      change cis _=0 at hh
      simp[hh] at H
  have H:=ContactExpr.eval_hasDerivAt (Rat.castHom ℂ) x u (fun _=>0) ud 0 hx hu hn E
  convert H using 1
  · funext t
    unfold contactComplexValue contactEval
    congr 1
    funext o;cases o <;> rfl
  · rw[Fintype.sum_option]
    simp only[ud,Option.elim_none,Option.elim_some,mul_zero,Finset.sum_const_zero,zero_add,add_zero]
    unfold contactComplexValue contactEval
    have he:(fun j=>u j 0)=contactUnitValues (contactU p) z:=by
      funext j
      cases j <;> simp[u,cis_zero,contactUnitValues]
    rw[he]

theorem actual_contact_circle_stationary (n:Fin 4→ℤ)(p:FourContactParam){z:ℂ}(hz:‖z‖=1)
    (hMax:∀z'∈unitCircle,contactRealValue (fourContactE n) p z'≤contactRealValue (fourContactE n) p z):
    contactComplexValue ((fourContactE n).eulerU none) p z=0:=by
  let E:=fourContactE n
  have hz0:z≠0:=by intro h;simp[h] at hz
  have hD:=contactCircle_derivative E p hz0
  have hU(t:ℝ):‖cis t*z‖=1:=by rw[norm_mul,cis_norm,hz,one_mul]
  have hRe:HasDerivAt (fun t=>contactRealValue E p (cis t*z))
      ((contactComplexValue (E.eulerU none) p z*Complex.I).re) 0:=by
    simpa only[Function.comp_apply,Complex.reCLM_apply,contactRealValue] using!
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hD
  have hLocal:IsLocalMax (fun t=>contactRealValue E p (cis t*z)) 0:=by
    apply IsMaxOn.isLocalMax (s:=univ) _ (by simp)
    intro t _
    simpa[cis_zero,E] using hMax (cis t*z) (hU t)
  have h0:=hLocal.hasDerivAt_eq_zero hRe
  have hE:(fun t=>(contactRealValue E p (cis t*z):ℂ))=(fun t=>contactComplexValue E p (cis t*z)):=
    funext fun t=>(contactComplex_realValue n p (hU t)).symm
  have hR:=hRe.ofReal_comp
  rw[hE,h0,Complex.ofReal_zero] at hR
  exact (mul_eq_zero.mp (hD.unique hR)).resolve_right Complex.I_ne_zero

/-- Genuine original complex stationary system from a full-support
extremum and its selected actual active contacts. -/
theorem actual_four_contact_critical {A B H:ℕ}(hn:normalizedTuple A B H)
    (p:FourContactParam)(hp:∀i,0<fourContactW (contactX p) i)
    (hOpt:circleNorm (fourTuple A B H) (fourContactCoefficients (contactX p) (contactU p))=
      (sidonConstant (fourTuple A B H))⁻¹):
    ∃m:ℕ,0<m∧m≤6∧∃z:Fin m→ℂ,∃w:Fin m→ℝ,
      Function.Injective z∧(∀i,‖z i‖=1)∧(∀i,0<w i)∧
      ActualContactCritical (Rat.castHom ℂ) (fourContactE (fourTuple A B H))
        (fun j=>(contactX p j:ℂ)) (contactU p) z (fun i=>(w i:ℂ))
        (((sidonConstant (fourTuple A B H))⁻¹)^2:ℝ):=by
  let n:=fourTuple A B H
  let E:=fourContactE n
  let T:ℝ:=(sidonConstant n)⁻¹^2
  obtain ⟨m,hm,hm6,z,w,hzI,hz,hw,hs,hEq⟩:=contact_caratheodory (contactRealGradient E p)
    (fourContact_active_convexHull hn p hp hOpt)
  have hZ(i:Fin m):‖z i‖=1:=(hz i).1
  have hMax(y:ℂ)(hy:‖y‖=1):contactRealValue E p y≤T:=by
    rw[fourContact_real_eq n p hy]
    have hh:=circleNorm_bound n (fourContactCoefficients (contactX p) (contactU p)) y hy
    rw[hOpt] at hh
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hCG(j:Fin 3 ⊕ Fin 2):∑i,(w i:ℂ)*contactComplexGradient E p (z i) j=0:=by
    have H:=congrFun hEq j
    simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at H
    calc
      _=∑i,(w i:ℂ)*(contactRealGradient E p (z i) j:ℂ):=by
        apply Finset.sum_congr rfl
        intro i _
        rw[contactComplexGradient_real n p (hZ i) j]
      _=0:=by simp_rw[←Complex.ofReal_mul,←Complex.ofReal_sum,H,Complex.ofReal_zero]
  refine ⟨m,hm,hm6,z,w,hzI,hZ,hw,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j hh
    have H:=cis_norm (p (.inr j))
    change cis _=0 at hh
    simp[hh] at H
  · intro i hh
    have H:=hZ i
    simp[hh] at H
  · intro i
    change contactComplexValue E p (z i)=(T:ℂ)
    rw[contactComplex_realValue n p (hZ i),(hz i).2]
  · intro i
    apply actual_contact_circle_stationary n p (hZ i)
    intro y hy
    rw[(hz i).2]
    exact hMax y hy
  · intro j
    exact hCG (.inl j)
  · intro j
    have hh:=hCG (.inr j)
    simp only[contactComplexGradient,Sum.elim_inr,←mul_assoc,←Finset.sum_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right Complex.I_ne_zero
  · rw[←Complex.ofReal_sum,hs,Complex.ofReal_one]

end
end R533.Actual
