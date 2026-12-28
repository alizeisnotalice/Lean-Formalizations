module
public import R533.ActualContactStationary

@[expose] public section
namespace R533.Actual
open Complex Finset Set Real Filter Polynomial
open scoped BigOperators ComplexConjugate Topology
noncomputable section

theorem contactClearedPolynomial_double_root {A B H:ℕ}(hn:normalizedTuple A B H)(p:FourContactParam)
    (T:ℝ){z:ℂ}(hz:‖z‖=1)
    (hVal:contactComplexValue (fourContactE (fourTuple A B H)) p z=(T:ℂ))
    (hStat:contactComplexValue ((fourContactE (fourTuple A B H)).eulerU none) p z=0):
    let P:=contactClearedPolynomial H (fourTuple A B H) (fourContactCoefficients (contactX p) (contactU p)) T
    P.IsRoot z∧P.derivative.IsRoot z:=by
  let n:=fourTuple A B H
  let E:=fourContactE n
  let a:=fourContactCoefficients (contactX p) (contactU p)
  let P:=contactClearedPolynomial H n a T
  change contactComplexValue E p z=(T:ℂ) at hVal
  change contactComplexValue (E.eulerU none) p z=0 at hStat
  have hz0:z≠0:=by intro h;simp[h] at hz
  have hU(t:ℝ):‖cis t*z‖=1:=by rw[norm_mul,cis_norm,hz,one_mul]
  have hPE(t:ℝ):P.eval (cis t*z)=(cis t*z)^H*(contactComplexValue E p (cis t*z)-(T:ℂ)):=by
    unfold P
    rw[contactClearedPolynomial_eval H n a T (contact_normalized_freq_bounds hn) (hU t)]
    unfold contactComplexValue
    rw[fourContactE_actual n (contactX p) (contactU p) _ (fun j=>cis_norm _) (hU t)]
  have hP0:P.IsRoot z:=by
    have h:=hPE 0
    simpa[cis_zero,hVal] using h
  have hF:=contactCircle_derivative E p hz0
  rw[hStat,zero_mul] at hF
  have hZ:HasDerivAt (fun t=>cis t*z) (Complex.I*z) 0:=by
    simpa[cis_zero] using (contact_hasDerivAt_cis_affine 0 1 0).mul_const z
  have hProduct:HasDerivAt (fun t=>P.eval (cis t*z)) 0 0:=by
    have hProd:=(hZ.pow H).mul (hF.sub_const (T:ℂ))
    rw[show (fun t=>P.eval (cis t*z))=(fun t=>(cis t*z)^H*(contactComplexValue E p (cis t*z)-(T:ℂ))) from funext hPE]
    simpa[Pi.mul_apply,Pi.pow_apply,cis_zero,hVal] using! hProd
  have hP:= (P.hasDerivAt (cis 0*z)).comp 0 hZ
  have hDP:P.derivative.eval z*(Complex.I*z)=0:=by
    simpa[cis_zero,Function.comp_def] using hP.unique hProduct
  refine ⟨hP0,?_⟩
  exact (mul_eq_zero.mp hDP).resolve_right (mul_ne_zero Complex.I_ne_zero hz0)

theorem actual_contact_count_le_H {A B H m:ℕ}(hn:normalizedTuple A B H)(p:FourContactParam)
    (hp:∀i,0<fourContactW (contactX p) i)(T:ℝ)(z:Fin m→ℂ)(w:Fin m→ℂ)
    (hzI:Function.Injective z)(hz:∀i,‖z i‖=1)
    (hc:ActualContactCritical (Rat.castHom ℂ) (fourContactE (fourTuple A B H))
       (fun j=>(contactX p j:ℂ)) (contactU p) z w (T:ℂ)):
    m≤H:=by
  classical
  let n:=fourTuple A B H
  let a:=fourContactCoefficients (contactX p) (contactU p)
  let P:=contactClearedPolynomial H n a T
  have haNe(i:Fin 4):a i≠0:=by
    unfold a fourContactCoefficients
    rw[fourContactW_real]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hp i).ne') (by
      intro h
      have H:=fourContactV_norm (contactU p) (fun j=>cis_norm _) i
      simp[h] at H)
  have hP:P≠0:=contactClearedPolynomial_ne_zero hn a T (haNe 0) (haNe 3)
  have hDouble(i:Fin m):2≤P.roots.count (z i):=by
    rw[Polynomial.count_roots]
    exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP).2
      (contactClearedPolynomial_double_root hn p T (hz i) (hc.contact_value i) (hc.contact_stationary i))
  let S:Finset ℂ:=Finset.univ.image z
  have hSub:S⊆P.roots.toFinset:=by
    intro a ha
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.1 ha
    exact Multiset.mem_toFinset.2 (Multiset.count_pos.1 (by linarith[hDouble i]))
  have hCard:S.card=m:=by simp[S,Finset.card_image_of_injective _ hzI]
  have hMass:2*m≤P.roots.card:=by
    calc
      _=∑_a∈S,2:=by simp[hCard,mul_comm]
      _≤∑a∈S,P.roots.count a:=Finset.sum_le_sum fun a ha=>by
        obtain ⟨i,_,rfl⟩:=Finset.mem_image.1 ha
        exact hDouble i
      _≤∑a∈P.roots.toFinset,P.roots.count a:=Finset.sum_le_sum_of_subset_of_nonneg hSub (by intros;positivity)
      _=P.roots.card:=Multiset.toFinset_sum_count_eq _
  have hD:=P.card_roots'
  have hDeg:=contactClearedPolynomial_degree H n a T (contact_normalized_freq_bounds hn)
  change P.natDegree≤2*H at hDeg
  omega

end
end R533.Actual
