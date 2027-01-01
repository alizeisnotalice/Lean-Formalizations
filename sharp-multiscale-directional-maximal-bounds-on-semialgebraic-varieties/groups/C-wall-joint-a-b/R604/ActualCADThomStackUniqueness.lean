module
public import R604.ActualCADStackSigns

@[expose] public section
namespace R604
open Polynomial Set
open scoped Classical
noncomputable section

theorem cadFullDerivativePattern_shifted {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (x:Ambient n)(a b:ℝ)
    (h:∀i:CADDerivativeIndex s D,sameRealSign
      ((cadSpecializedRealPolynomial F i x).eval a)
      ((cadSpecializedRealPolynomial F i x).eval b))
    (i:CADDerivativeIndex s D)(j:ℕ):
    sameRealSign ((Polynomial.derivative^[j] (cadSpecializedRealPolynomial F i x)).eval a)
      ((Polynomial.derivative^[j] (cadSpecializedRealPolynomial F i x)).eval b):=by
  rw [cadSpecializedRealPolynomial_iterated_derivative,
      ←Function.iterate_add_apply]
  by_cases hj:j+i.2.val≤D
  · let l:CADDerivativeIndex s D:=(i.1,⟨j+i.2.val,by omega⟩)
    have H:=h l
    rw [cadSpecializedRealPolynomial_iterated_derivative] at H
    exact H
  · have hN:(parameterPolynomialSpecialize (splitLastPolynomial (F i.1)) x).natDegree≤D:=
      Polynomial.natDegree_map_le.trans ((splitLastPolynomial_natDegree (F i.1)).trans (hF i.1))
    have H: (parameterPolynomialSpecialize (splitLastPolynomial (F i.1)) x).natDegree < j+i.2.val:=by omega
    rw [Polynomial.iterate_derivative_eq_zero H]
    simp [sameRealSign]

theorem cadFullDerivativePattern_no_intervening_roots {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (x:Ambient n){a b:ℝ}(hab:a<b)
    (h:∀i:CADDerivativeIndex s D,sameRealSign
      ((cadSpecializedRealPolynomial F i x).eval a)
      ((cadSpecializedRealPolynomial F i x).eval b)):
    ∀t∈Icc a b,t∉cadRealRootUnion (D:=D) F x:=by
  intro t ht hT
  obtain ⟨i,_,hRoot⟩:=Finset.mem_biUnion.mp hT
  let p:=cadSpecializedRealPolynomial F i x
  have hp:p≠0:=fun H=>by change t∈p.roots.toFinset at hRoot;simp [H] at hRoot
  have hpD:p.natDegree≤D:=cadProjectedDerivative_specialized_natDegree F hF i x
  have hS:∀j≤D,sameRealSign ((Polynomial.derivative^[j] p).eval a)
      ((Polynomial.derivative^[j] p).eval b):=
    fun j _=>cadFullDerivativePattern_shifted F hF x a b h i j
  have htRoot:p.eval t=0:=(Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hRoot)
  have hSeg:=actual_polynomial_thom_sign_segment D p hpD hab.le hS t ht
  have ha:p.eval a=0:=sameRealSign_zero_right (sameRealSign_symm hSeg) htRoot
  have hb:p.eval b=0:=sameRealSign_zero_right (h i) ha
  exact hab.ne (actual_polynomial_thom_root_unique hp hpD ha hb hS)

theorem cutLabel_eq_of_no_roots {T:Finset ℝ}{a b:ℝ}(hab:a≤b)
    (h:∀t∈Icc a b,t∉T):cutLabel T a=cutLabel T b:=by
  have hF:T.filter (·<a)=T.filter (·<b):=by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht,hL⟩
      exact ⟨ht,hL.trans_le hab⟩
    · rintro ⟨ht,hL⟩
      refine ⟨ht,?_⟩
      by_contra! HH
      exact h t ⟨HH,hL.le⟩ ht
  apply Prod.ext
  · apply Fin.ext
    change (T.filter (·<a)).card=(T.filter (·<b)).card
    rw [hF]
  · simp [cutLabel,h a ⟨le_rfl,hab⟩,h b ⟨hab,le_rfl⟩]

/-- Full derivative sign patterns classify exactly the actual ordered root
sections and open sectors on any fixed fibre. No exponentially enumerated
sign patterns and no assumptions about root multiplicity are used. -/
theorem cadFullDerivativePattern_iff_label {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (x:Ambient n)(a b:ℝ):
    (∀i:CADDerivativeIndex s D,sameRealSign
      ((cadSpecializedRealPolynomial F i x).eval a)
      ((cadSpecializedRealPolynomial F i x).eval b))↔
    cutLabel (cadRealRootUnion (D:=D) F x) a=cutLabel (cadRealRootUnion (D:=D) F x) b:=by
  constructor
  · intro H
    rcases lt_trichotomy a b with hab|rfl|hab
    · exact cutLabel_eq_of_no_roots hab.le (cadFullDerivativePattern_no_intervening_roots F hF x hab H)
    · rfl
    · exact (cutLabel_eq_of_no_roots hab.le
        (cadFullDerivativePattern_no_intervening_roots F hF x hab (fun i=>sameRealSign_symm (H i)))).symm
  · intro H i
    exact cad_same_fiberLabel_same_sign F x i a b H

end
end R604
