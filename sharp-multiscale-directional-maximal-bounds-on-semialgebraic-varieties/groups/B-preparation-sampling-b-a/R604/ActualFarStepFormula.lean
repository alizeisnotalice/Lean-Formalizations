module
public import R604.PublicPaperVocabulary
public import R604.ActualColumnGraphSubstitution

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadVectorEqualFormula

theorem cadVectorEqualFormula_exact {M n:ℕ}(P Q:Fin n→MvPolynomial (Fin M) ℝ)(x:Ambient M):
    (cadVectorEqualFormula P Q).holds x↔cadVectorEval P x=cadVectorEval Q x:=by
  rw [cadVectorEqualFormula,SAExpr.fixedAll_exact]
  constructor
  · intro h
    ext i
    have H:=h i
    change saEval (P i-Q i) x=0 at H
    simpa [saEval,cadVectorEval,sub_eq_zero] using H
  · intro h i
    have H:=congrArg (fun z:Ambient n=>z i) h
    change saEval (P i-Q i) x=0
    simpa [saEval,cadVectorEval,sub_eq_zero] using H

theorem cadVectorEqualFormula_bound {M n L:ℕ}(P Q:Fin n→MvPolynomial (Fin M) ℝ)
    (hP:∀i,(P i).totalDegree≤L)(hQ:∀i,(Q i).totalDegree≤L):
    (cadVectorEqualFormula P Q).size≤1+2*n∧(cadVectorEqualFormula P Q).degree≤L:=by
  have Hs:=SAExpr.andList_size_bound (D:=1) (Finset.univ.toList.map (fun i:Fin n=>SAExpr.eqZero (P i-Q i))) (by
    intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha;simp [SAExpr.size])
  have Hd:=SAExpr.andList_degree_bound (D:=L) (Finset.univ.toList.map (fun i:Fin n=>SAExpr.eqZero (P i-Q i))) (by
    intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha;exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hP i) (hQ i)))
  have : (cadVectorEqualFormula P Q).size≤1+2*n:=by simpa [cadVectorEqualFormula,SAExpr.fixedAll,mul_comm] using Hs
  exact ⟨this,Hd⟩

end
end R604
