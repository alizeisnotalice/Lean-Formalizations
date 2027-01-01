module
public import R604.ActualParameterizedLogMonotone

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem cadFixedBivariate_coeff {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(y:Ambient n)(i:ℕ):
    (cadFixedBivariate p y).coeff i=parameterPolynomialSpecialize (splitLastPolynomial ((splitLastPolynomial p).coeff i)) y:=by
  apply Polynomial.funext
  intro t
  rw [splitLastPolynomial_eval]
  have h:=congrArg (fun q:Polynomial ℝ=>q.coeff i) (cadFixedBivariate_at p y t)
  unfold bivariateAt parameterPolynomialSpecialize at h
  simp only [Polynomial.coeff_map] at h
  exact h

def cadParameterizedCoefficientCut {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(D:ℕ)(y:Ambient n):Finset ℝ:=
  (Finset.univ:Finset (Fin (D+1))).biUnion (fun i=>cadComplexRealPartCut ((splitLastPolynomial p).coeff i.val) y)

theorem cadParameterizedCoefficientCut_exact {n:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(D:ℕ)(y:Ambient n):
    cadParameterizedCoefficientCut p D y=bivariateCoeffCut (cadFixedBivariate p y) D:=by
  ext t
  simp only [cadParameterizedCoefficientCut,bivariateCoeffCut,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_range]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i.val,i.isLt,?_⟩
    rw [cadFixedBivariate_coeff]
    exact hi
  · rintro ⟨i,hi,ht⟩
    refine ⟨⟨i,hi⟩,?_⟩
    rw [cadFixedBivariate_coeff] at ht
    exact ht

theorem cadParameterizedCoefficientCut_card {n D:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤D)(y:Ambient n):
    (cadParameterizedCoefficientCut p D y).card≤(D+1)*D:=by
  rw [cadParameterizedCoefficientCut_exact]
  exact bivariateCoeffCut_card (cadFixedBivariate_degree p hp y)

theorem cadSplitCoeff_degree_le {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hp:p.totalDegree≤D)(i:ℕ):
    ((splitLastPolynomial p).coeff i).totalDegree≤D:=by
  by_cases h:((splitLastPolynomial p).coeff i)=0
  · simp [h]
  · exact (Nat.le_add_right _ _).trans ((splitLastPolynomial_coeff_degree p i h).trans hp)

def cadParameterizedCoefficientCutFormula {n D:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤D):SAExpr (n+1):=
  SAExpr.orList ((List.finRange (D+1)).map (fun i=>cadComplexRealPartFormula ((splitLastPolynomial p).coeff i.val) (cadSplitCoeff_degree_le p hp i.val)))

theorem cadParameterizedCoefficientCutFormula_exact {n D:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤D)(y:Ambient n)(t:ℝ):
    (cadParameterizedCoefficientCutFormula p hp).holds (concatAmbient y (scalarPoint t))↔t∈cadParameterizedCoefficientCut p D y:=by
  unfold cadParameterizedCoefficientCutFormula cadParameterizedCoefficientCut
  simp only [SAExpr.orList_exact,List.mem_map,List.mem_finRange,true_and,Finset.mem_biUnion,Finset.mem_univ]
  constructor
  · rintro ⟨b,⟨i,rfl⟩,hb⟩
    exact ⟨i,(cadComplexRealPartFormula_exact _ _ _ _).mp hb⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,⟨i,rfl⟩,(cadComplexRealPartFormula_exact _ _ _ _).mpr hi⟩

def cadParameterizedCoefficientCutBudget (n D:ℕ):ℕ:=1+(D+1)*(cadQEBudget (n+1) (2*(D+1)+6)+1)+cadQEBudget (n+1) (2*(D+1)+6)

theorem cadParameterizedCoefficientCutFormula_bound {n D:ℕ}(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤D):
    (cadParameterizedCoefficientCutFormula p hp).size≤cadParameterizedCoefficientCutBudget n D∧
      (cadParameterizedCoefficientCutFormula p hp).degree≤cadParameterizedCoefficientCutBudget n D:=by
  unfold cadParameterizedCoefficientCutFormula
  let B:=cadQEBudget (n+1) (2*(D+1)+6)
  have H:=SAExpr.orList_bound ((List.finRange (D+1)).map (fun i=>cadComplexRealPartFormula ((splitLastPolynomial p).coeff i.val) (cadSplitCoeff_degree_le p hp i.val))) (S:=B) (D:=B) (by
    intro b hb
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hb
    exact cadComplexRealPartFormula_bound _ _)
  rw [List.length_map,List.length_finRange] at H
  exact ⟨H.1.trans (Nat.le_add_right _ _),H.2.trans (Nat.le_add_left _ _)⟩

end
end R604
