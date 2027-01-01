module
public import R604.ActualUniformLogCut

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadUniformLogRowFormula {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤2*D):SAExpr (n+1):=
  .disj (cadParameterizedCoefficientCutFormula p hp)
    (SAExpr.orList ((List.finRange 5).map (fun i=>cadUniformBooleanCutFormula (cadUniformLogQuery a hS hD p hp i) (cadUniformLogQuery_bound a hS hD p hp i).2)))

theorem cadUniformLogRowFormula_exact {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤2*D)(y:Ambient n)(t:ℝ):
    (cadUniformLogRowFormula a hS hD p hp).holds (concatAmbient y (scalarPoint t))↔t∈cadUniformLogRowCut a hS hD p hp y:=by
  unfold cadUniformLogRowFormula cadUniformLogRowCut
  simp only [SAExpr.holds,cadParameterizedCoefficientCutFormula_exact,Finset.mem_union,SAExpr.orList_exact,List.mem_map,List.mem_finRange,true_and,Finset.mem_biUnion,Finset.mem_univ]
  apply or_congr_right
  constructor
  · rintro ⟨b,⟨i,rfl⟩,hb⟩
    exact ⟨i,(cadUniformBooleanCutFormula_exact _ _ _ _).mp hb⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,⟨i,rfl⟩,(cadUniformBooleanCutFormula_exact _ _ _ _).mpr hi⟩

def cadUniformLogRowFormulaBudget (n D:ℕ):ℕ:=
  cadParameterizedCoefficientCutBudget n (2*D)+5*(cadUniformBooleanCutBudget n (cadUniformLogQueryBudget n D)+1)+2+cadUniformBooleanCutBudget n (cadUniformLogQueryBudget n D)

theorem cadUniformLogRowFormula_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(p:MvPolynomial (Fin (n+2)) ℝ)(hp:p.totalDegree≤2*D):
    (cadUniformLogRowFormula a hS hD p hp).size≤cadUniformLogRowFormulaBudget n D∧(cadUniformLogRowFormula a hS hD p hp).degree≤cadUniformLogRowFormulaBudget n D:=by
  let B:=cadUniformBooleanCutBudget n (cadUniformLogQueryBudget n D)
  have H:=SAExpr.orList_bound ((List.finRange 5).map (fun i=>cadUniformBooleanCutFormula (cadUniformLogQuery a hS hD p hp i) (cadUniformLogQuery_bound a hS hD p hp i).2)) (S:=B) (D:=B) (by
    intro b hb
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hb
    exact cadUniformBooleanCutFormula_bound _ (cadUniformLogQuery_bound a hS hD p hp i).1 (cadUniformLogQuery_bound a hS hD p hp i).2)
  rw [List.length_map,List.length_finRange] at H
  have HC:=cadParameterizedCoefficientCutFormula_bound p hp
  simp only [cadUniformLogRowFormula,SAExpr.size,SAExpr.degree,max_le_iff,cadUniformLogRowFormulaBudget]
  exact ⟨by omega,by omega,by omega⟩

def cadUniformLogCutFormula {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):SAExpr (n+1):=
  .disj (.eqZero (MvPolynomial.X (Fin.last n)))
    (.disj (cadUniformBooleanCutFormula (cadGraphDifferentiabilityQuery a hS hD) (cadGraphDifferentiabilityQuery_bound a hS hD).2)
      (.disj (cadUniformBooleanCutFormula (cadUniformLogZeroQuery a hS hD) (cadUniformLogZeroQuery_bound a hS hD).2)
        (SAExpr.orList ((cadUniformLogAtoms a D).attach.toList.map (fun p=>cadUniformLogRowFormula a hS hD p.val (cadUniformLogAtoms_degree a hD p.val p.property))))))

theorem cadUniformLogCutFormula_exact {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)(y:Ambient n)(t:ℝ):
    (cadUniformLogCutFormula a hS hD).holds (concatAmbient y (scalarPoint t))↔t∈cadUniformLogCut a hS hD y:=by
  let f:=cadGraphDifferentiabilityQuery a hS hD
  let g:=cadUniformLogZeroQuery a hS hD
  let F:=cadUniformBooleanCutFormula f (cadGraphDifferentiabilityQuery_bound a hS hD).2
  let G:=cadUniformBooleanCutFormula g (cadUniformLogZeroQuery_bound a hS hD).2
  let R:=(cadUniformLogAtoms a D).attach.toList.map (fun p=>cadUniformLogRowFormula a hS hD p.val (cadUniformLogAtoms_degree a hD p.val p.property))
  change ((saEval (MvPolynomial.X (Fin.last n)) (concatAmbient y (scalarPoint t))=0)∨F.holds (concatAmbient y (scalarPoint t))∨G.holds (concatAmbient y (scalarPoint t))∨(SAExpr.orList R).holds (concatAmbient y (scalarPoint t))) ↔ t∈cadUniformLogCut a hS hD y
  have hF:F.holds (concatAmbient y (scalarPoint t))↔t∈cadUniformBooleanCut f y:=cadUniformBooleanCutFormula_exact _ _ _ _
  have hG:G.holds (concatAmbient y (scalarPoint t))↔t∈cadUniformBooleanCut g y:=cadUniformBooleanCutFormula_exact _ _ _ _
  have hR:(SAExpr.orList R).holds (concatAmbient y (scalarPoint t))↔∃p:(cadUniformLogAtoms a D),t∈cadUniformLogRowCut a hS hD p.val (cadUniformLogAtoms_degree a hD p.val p.property) y:=by
    unfold R
    simp only [SAExpr.orList_exact,List.mem_map,Finset.mem_toList,Finset.mem_attach,true_and]
    constructor
    · rintro ⟨b,⟨p,rfl⟩,hb⟩
      exact ⟨p,(cadUniformLogRowFormula_exact _ _ _ _ _ _ _).mp hb⟩
    · rintro ⟨p,hp⟩
      exact ⟨_,⟨p,rfl⟩,(cadUniformLogRowFormula_exact _ _ _ _ _ _ _).mpr hp⟩
  have hX:saEval (MvPolynomial.X (Fin.last n)) (concatAmbient y (scalarPoint t))=t:=by simp [saEval,concatAmbient_last]
  have hCut:t∈cadUniformLogCut a hS hD y↔
      (t=0∨(t∈cadUniformBooleanCut f y∨t∈cadUniformBooleanCut g y)∨∃p:(cadUniformLogAtoms a D),t∈cadUniformLogRowCut a hS hD p.val (cadUniformLogAtoms_degree a hD p.val p.property) y):=by
    unfold cadUniformLogCut
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_biUnion,Finset.mem_attach,true_and]
    rfl
  constructor
  · intro h
    apply hCut.mpr
    rcases h with h|h|h|h
    · exact Or.inl (hX ▸ h)
    · exact Or.inr (Or.inl (Or.inl (hF.mp h)))
    · exact Or.inr (Or.inl (Or.inr (hG.mp h)))
    · exact Or.inr (Or.inr (hR.mp h))
  · intro h
    rcases hCut.mp h with h|h|h
    · exact Or.inl (hX.symm ▸ h)
    · rcases h with h|h
      · exact Or.inr (Or.inl (hF.mpr h))
      · exact Or.inr (Or.inr (Or.inl (hG.mpr h)))
    · exact Or.inr (Or.inr (Or.inr (hR.mpr h)))

def cadUniformLogCutFormulaBudget (n D:ℕ):ℕ:=
  6+cadUniformBooleanCutBudget n (cadUniformLogDiffBudget n D)+cadUniformBooleanCutBudget n (cadUniformLogQueryBudget n D)+
    (D*(D+1))*(cadUniformLogRowFormulaBudget n D+1)+cadUniformLogRowFormulaBudget n D

theorem cadUniformLogCutFormula_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):
    (cadUniformLogCutFormula a hS hD).size≤cadUniformLogCutFormulaBudget n D∧(cadUniformLogCutFormula a hS hD).degree≤cadUniformLogCutFormulaBudget n D:=by
  have H:=SAExpr.orList_bound ((cadUniformLogAtoms a D).attach.toList.map (fun p=>cadUniformLogRowFormula a hS hD p.val (cadUniformLogAtoms_degree a hD p.val p.property))) (S:=cadUniformLogRowFormulaBudget n D) (D:=cadUniformLogRowFormulaBudget n D) (by
    intro b hb
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hb
    exact cadUniformLogRowFormula_bound _ _ _ _ _)
  rw [List.length_map,Finset.length_toList,Finset.card_attach] at H
  have hRows:=Nat.mul_le_mul_right (cadUniformLogRowFormulaBudget n D+1) (cadUniformLogAtoms_card a hS)
  have hd:=cadGraphDifferentiabilityQuery_bound a hS hD
  have hd':(cadGraphDifferentiabilityQuery a hS hD).size≤cadUniformLogDiffBudget n D∧(cadGraphDifferentiabilityQuery a hS hD).degree≤cadUniformLogDiffBudget n D:=hd
  have Hdiff:=cadUniformBooleanCutFormula_bound _ hd.1 hd.2
  change (cadUniformBooleanCutFormula (cadGraphDifferentiabilityQuery a hS hD) hd.2).size≤cadUniformBooleanCutBudget n (cadUniformLogDiffBudget n D)∧(cadUniformBooleanCutFormula (cadGraphDifferentiabilityQuery a hS hD) hd.2).degree≤cadUniformBooleanCutBudget n (cadUniformLogDiffBudget n D) at Hdiff
  have Hzero:=cadUniformBooleanCutFormula_bound _ (cadUniformLogZeroQuery_bound a hS hD).1 (cadUniformLogZeroQuery_bound a hS hD).2
  simp only [cadUniformLogCutFormula,SAExpr.size,SAExpr.degree,MvPolynomial.totalDegree_X,max_le_iff,cadUniformLogCutFormulaBudget]
  refine ⟨by omega,by omega,by omega,by omega,by omega⟩

end
end R604
