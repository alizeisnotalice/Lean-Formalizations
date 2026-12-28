module
public import R533.ActualContactDoubleRoots

@[expose] public section
namespace R533.Actual
open Complex Finset Set Real Filter Polynomial
open scoped BigOperators ComplexConjugate Topology
noncomputable section

def contactWeightSlope (v:FourContactParam):Fin 4→ℝ:=
  Fin.cases (-∑j:Fin 3,v (.inl j)) (fun j=>v (.inl j))
def contactPhaseSlope (v:FourContactParam):Fin 4→ℝ:=![0,0,v (.inr 0),v (.inr 1)]
def contactTerm (n:Fin 4→ℤ)(p:FourContactParam)(z:ℂ)(i:Fin 4):ℂ:=
  fourContactV (contactU p) i*z^(n i)

def contactP (n:Fin 4→ℤ)(p:FourContactParam)(z:ℂ):ℂ:=
  evalLaurent n (fourContactCoefficients (contactX p) (contactU p)) z

theorem contactP_sum (n:Fin 4→ℤ)(p:FourContactParam)(z:ℂ):
    contactP n p z=∑i,(fourContactW (contactX p) i:ℝ)*contactTerm n p z i:=by
  unfold contactP evalLaurent fourContactCoefficients contactTerm
  apply Finset.sum_congr rfl
  intro i _
  rw[fourContactW_real]
  ring

theorem contactWeight_path (p v:FourContactParam)(t:ℝ)(i:Fin 4):
    fourContactW (contactX (p+t•v)) i=fourContactW (contactX p) i+t*contactWeightSlope v i:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp only[fourContactW,contactWeightSlope,Fin.cases_zero,contactX,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_add_distrib,←Finset.mul_sum]
    ring
  · rfl

theorem contactPhase_path (p v:FourContactParam)(t:ℝ)(i:Fin 4):
    fourContactV (contactU (p+t•v)) i=fourContactV (contactU p) i*cis (t*contactPhaseSlope v i):=by
  fin_cases i <;> simp[fourContactV,contactU,contactPhaseSlope,Pi.add_apply,Pi.smul_apply,smul_eq_mul,cis_add,cis_zero]

theorem contactP_directional_derivative (n:Fin 4→ℤ)(p v:FourContactParam)(z:ℂ):
    HasDerivAt (fun t:ℝ=>contactP n (p+t•v) z)
      (∑i,((contactWeightSlope v i:ℂ)+(fourContactW (contactX p) i:ℝ)*(contactPhaseSlope v i:ℂ)*Complex.I)*
        contactTerm n p z i) 0:=by
  have hW(i:Fin 4):HasDerivAt (fun t:ℝ=>(fourContactW (contactX (p+t•v)) i:ℝ))
      (contactWeightSlope v i) 0:=by
    simp_rw[contactWeight_path]
    convert (hasDerivAt_const (0:ℝ) (fourContactW (contactX p) i)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (contactWeightSlope v i)) using 1 <;> first | rfl | simp
  have hV(i:Fin 4):HasDerivAt (fun t:ℝ=>contactTerm n (p+t•v) z i)
      ((contactPhaseSlope v i:ℂ)*Complex.I*contactTerm n p z i) 0:=by
    have he:(fun t:ℝ=>contactTerm n (p+t•v) z i)=fun t=>contactTerm n p z i*cis (0+t*contactPhaseSlope v i):=by
      funext t
      unfold contactTerm
      rw[contactPhase_path,zero_add]
      ring
    rw[he]
    have hh:=(contact_hasDerivAt_cis_affine 0 (contactPhaseSlope v i) 0).const_mul (contactTerm n p z i)
    convert hh using 1 <;> simp[cis_zero] <;> ring
  simp_rw[contactP_sum]
  have H:=HasDerivAt.sum (u:=Finset.univ) (fun i _=>(hW i).ofReal_comp.mul (hV i))
  convert H using 1
  · funext t
    simp[Finset.sum_apply]
  · apply Finset.sum_congr rfl
    intro i _
    rw[zero_smul,add_zero]
    ring

theorem contact_gradient_direction_formula (n:Fin 4→ℤ)(p v:FourContactParam){z:ℂ}(hz:‖z‖=1):
    (∑j,contactRealGradient (fourContactE n) p z j*v j)=
      2*(conj (contactP n p z)*
       (∑i,((contactWeightSlope v i:ℂ)+(fourContactW (contactX p) i:ℝ)*(contactPhaseSlope v i:ℂ)*Complex.I)*
          contactTerm n p z i)).re:=by
  have hz0:z≠0:=by intro h;simp[h] at hz
  let d:ℂ:=∑i,((contactWeightSlope v i:ℂ)+(fourContactW (contactX p) i:ℝ)*(contactPhaseSlope v i:ℂ)*Complex.I)*
          contactTerm n p z i
  have hD:HasDerivAt (fun t:ℝ=>contactP n (p+t•v) z) d 0:=contactP_directional_derivative n p v z
  have hC:HasDerivAt (fun t:ℝ=>conj (contactP n (p+t•v) z)) (conj d) 0:=by
    simpa only[Function.comp_apply,Complex.conjCLE_apply] using!
      (Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt 0 hD
  have hh:=hC.mul hD
  have hReal:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh
  have he:(fun t=>contactRealValue (fourContactE n) (p+t•v) z)=
      (fun t:ℝ=>(conj (contactP n (p+t•v) z)*contactP n (p+t•v) z).re):=by
    funext t
    rw[fourContact_real_eq n _ hz,←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
    rfl
  have hG:=contactReal_directional_derivative (fourContactE n) p v 0 hz0
  rw[he] at hG
  have hR:HasDerivAt (fun t:ℝ=>(conj (contactP n (p+t•v) z)*contactP n (p+t•v) z).re)
      (2*(conj (contactP n p z)*d).re) 0:=by
    convert hReal using 1
    · rfl
    · simp only[zero_smul,add_zero,Complex.reCLM_apply,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
  simpa[zero_smul,add_zero,d] using hG.unique hR

theorem contact_gradient_weight (n:Fin 4→ℤ)(p:FourContactParam){z:ℂ}(hz:‖z‖=1)(j:Fin 3):
    contactRealGradient (fourContactE n) p z (.inl j)=
      2*(conj (contactP n p z)*(contactTerm n p z j.succ-contactTerm n p z 0)).re:=by
  let v:FourContactParam:=Pi.single (.inl j) 1
  have h:=contact_gradient_direction_formula n p v hz
  have hL:(∑k,contactRealGradient (fourContactE n) p z k*v k)=contactRealGradient (fourContactE n) p z (.inl j):=by
    simp only[v,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw[hL] at h
  rw[h]
  apply congrArg (fun s:ℂ=>2*(conj (contactP n p z)*s).re)
  have h1:contactWeightSlope v 1=v (.inl 0):=rfl
  have h2:contactWeightSlope v 2=v (.inl 1):=rfl
  have h3:contactWeightSlope v 3=v (.inl 2):=rfl
  rw[Fin.sum_univ_four,h1,h2,h3]
  fin_cases j <;> simp[contactWeightSlope,contactPhaseSlope,v,Pi.single_apply,Fin.sum_univ_three] <;> ring

theorem contact_gradient_phase (n:Fin 4→ℤ)(p:FourContactParam){z:ℂ}(hz:‖z‖=1)(j:Fin 2):
    contactRealGradient (fourContactE n) p z (.inr j)=
      2*(conj (contactP n p z)*((fourContactW (contactX p) ((j.succ).succ):ℝ)*Complex.I*
        contactTerm n p z ((j.succ).succ))).re:=by
  let v:FourContactParam:=Pi.single (.inr j) 1
  have h:=contact_gradient_direction_formula n p v hz
  have hL:(∑k,contactRealGradient (fourContactE n) p z k*v k)=contactRealGradient (fourContactE n) p z (.inr j):=by
    simp only[v,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw[hL] at h
  rw[h]
  apply congrArg (fun s:ℂ=>2*(conj (contactP n p z)*s).re)
  have h1:contactWeightSlope v 1=v (.inl 0):=rfl
  have h2:contactWeightSlope v 2=v (.inl 1):=rfl
  have h3:contactWeightSlope v 3=v (.inl 2):=rfl
  rw[Fin.sum_univ_four,h1,h2,h3]
  fin_cases j <;> simp[contactWeightSlope,contactPhaseSlope,v,Pi.single_apply,Fin.sum_univ_three] <;> ring

end
end R533.Actual
