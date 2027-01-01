module
public import R604.ActualComplexRootPolynomial

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadNonzeroFiberFormula {n k:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(D:ℕ):SAExpr (n+k):=
  .neg (SAExpr.andList ((List.finRange (D+1)).map (fun i=>.eqZero (cadLiftBasePolynomial ((splitLastPolynomial p).coeff i.val)))))

theorem cadNonzeroFiberFormula_exact {n k D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D)
    (y:Ambient n)(v:Fin k→ℝ):
    (cadNonzeroFiberFormula p D).holds (cadTuplePoint y v)↔parameterPolynomialSpecialize (splitLastPolynomial p) y≠0:=by
  unfold cadNonzeroFiberFormula
  simp only [SAExpr.holds,SAExpr.andList_exact,List.mem_map,List.mem_finRange,true_and,forall_exists_index]
  have H: (∀b:SAExpr (n+k), ∀i:Fin (D+1), SAExpr.eqZero (cadLiftBasePolynomial ((splitLastPolynomial p).coeff i.val))=b→b.holds (cadTuplePoint y v))↔
      ∀i:Fin (D+1), saEval ((splitLastPolynomial p).coeff i.val) y=0:=by
    constructor
    · intro h i
      have H:=h _ i rfl
      change saEval (cadLiftBasePolynomial _) _=0 at H
      rwa [cadLiftBasePolynomial_eval] at H
    · rintro h b i rfl
      change saEval (cadLiftBasePolynomial _) _=0
      rw [cadLiftBasePolynomial_eval]
      exact h i
  rw [H]
  apply not_congr
  constructor
  · intro hg
    ext i
    rw [parameterPolynomialSpecialize,Polynomial.coeff_map]
    change saEval ((splitLastPolynomial p).coeff i) y=0
    by_cases hi:i≤D
    · exact hg ⟨i,Nat.lt_succ_of_le hi⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ((splitLastPolynomial_natDegree p).trans hD) (lt_of_not_ge hi))]
      simp [saEval]
  · intro h i
    have K:=congrArg (fun q:Polynomial ℝ=>q.coeff i.val) h
    rw [parameterPolynomialSpecialize,Polynomial.coeff_map,Polynomial.coeff_zero] at K
    exact K

theorem cadNonzeroFiberFormula_bound {n k D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D):
    (cadNonzeroFiberFormula (k:=k) p D).size≤2*(D+1)+2∧(cadNonzeroFiberFormula (k:=k) p D).degree≤D:=by
  have H:=SAExpr.andList_bound ((List.finRange (D+1)).map (fun i=>SAExpr.eqZero (cadLiftBasePolynomial (k:=k) ((splitLastPolynomial p).coeff i.val)))) (D:=max D 1) (by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    refine ⟨by simp [SAExpr.size],?_⟩
    change (cadLiftBasePolynomial _).totalDegree≤max D 1
    apply (cadLiftBasePolynomial_degree _).trans
    by_cases h:((splitLastPolynomial p).coeff i.val)=0
    · simp [h]
    · exact (Nat.le_add_right _ _).trans ((splitLastPolynomial_coeff_degree p i.val h).trans (hD.trans (le_max_left _ _))))
  -- Separate formula length from atom-degree budget, since a degree-zero fiber may be constant.
  constructor
  · unfold cadNonzeroFiberFormula
    simp only [SAExpr.size]
    have H:∀l:List (Fin (D+1)),(SAExpr.andList (l.map (fun i=>SAExpr.eqZero (cadLiftBasePolynomial (k:=k) ((splitLastPolynomial p).coeff i.val))))).size=1+2*l.length:=by
      intro l
      induction l with
      | nil=>rfl
      | cons i l ih=>simp [SAExpr.andList,SAExpr.size,ih];omega
    rw [H,List.length_finRange]
    omega
  · unfold cadNonzeroFiberFormula
    simp only [SAExpr.degree]
    have H:∀l:List (Fin (D+1)),(SAExpr.andList (l.map (fun i=>SAExpr.eqZero (cadLiftBasePolynomial (k:=k) ((splitLastPolynomial p).coeff i.val))))).degree≤D:=by
      intro l
      induction l with
      | nil=>simp [SAExpr.andList,SAExpr.degree]
      | cons i l ih=>
        simp only [List.map_cons,SAExpr.andList,SAExpr.degree,max_le_iff]
        refine ⟨(cadLiftBasePolynomial_degree _).trans ?_,ih⟩
        by_cases h:((splitLastPolynomial p).coeff i.val)=0
        · simp [h]
        · exact (Nat.le_add_right _ _).trans ((splitLastPolynomial_coeff_degree p i.val h).trans hD)
    exact H _

def cadComplexRootFormula {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ):SAExpr (n+2):=
  .conj (cadNonzeroFiberFormula p D) (.conj (.eqZero (cadComplexRootRePolynomial p D)) (.eqZero (cadComplexRootImPolynomial p D)))

theorem cadComplexRootFormula_bound {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D):
    (cadComplexRootFormula (D:=D) p).size≤2*(D+1)+6∧(cadComplexRootFormula (D:=D) p).degree≤2*(D+1)+6:=by
  have H:=cadNonzeroFiberFormula_bound (k:=2) p hD
  simp only [cadComplexRootFormula,SAExpr.size,SAExpr.degree,max_le_iff]
  refine ⟨by omega,by omega,?_,?_⟩
  · exact (cadComplexRootRePolynomial_degree p hD).trans (by omega)
  · exact (cadComplexRootImPolynomial_degree p hD).trans (by omega)

theorem cadComplexRootFormula_exact {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D)(y:Ambient n)(r s:ℝ):
    (cadComplexRootFormula (D:=D) p).holds (cadTuplePoint y ![r,s])↔
      (⟨r,s⟩:ℂ)∈((parameterPolynomialSpecialize (splitLastPolynomial p) y).map Complex.ofRealHom).roots:=by
  let q:=parameterPolynomialSpecialize (splitLastPolynomial p) y
  unfold cadComplexRootFormula
  simp only [SAExpr.holds]
  change (cadNonzeroFiberFormula p D).holds _∧saEval _ _=0∧saEval _ _=0↔_
  rw [cadNonzeroFiberFormula_exact p hD,cadComplexRootRePolynomial_eval p hD,cadComplexRootImPolynomial_eval p hD]
  change q≠0∧((q.map Complex.ofRealHom).eval ⟨r,s⟩).re=0∧((q.map Complex.ofRealHom).eval ⟨r,s⟩).im=0↔_
  change q≠0∧((q.map Complex.ofRealHom).eval ⟨r,s⟩).re=(0:ℂ).re∧((q.map Complex.ofRealHom).eval ⟨r,s⟩).im=(0:ℂ).im↔(⟨r,s⟩:ℂ)∈(q.map Complex.ofRealHom).roots
  rw [←Complex.ext_iff,Polynomial.mem_roots']
  have hf:Function.Injective Complex.ofRealHom:=Complex.ofReal_injective
  simp [Polynomial.IsRoot,Polynomial.map_eq_zero_iff hf]

end
end R604
