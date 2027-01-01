module
public import R604.PublicPaperVocabulary
public import R604.ActualWallGenericFrequency
public import R604.ActualLinearRepresentationFormula
public import R604.ActualFiniteCutFormula

@[expose] public section
namespace R604
open Set MeasureTheory Filter MvPolynomial Polynomial
open scoped Classical Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: wallZeroBudgetPoly

theorem actual_wall_zero_union_complexity {k n d D:ℕ}(S:Set (Ambient k))
    (X:Fin d→Ambient k→Ambient n)(A:Fin d→SAExpr (k+n))
    (hAS:∀i,(A i).size≤D)(hAD:∀i,(A i).degree≤D)
    (hA:∀i z v,(A i).holds (concatAmbient z v)↔z∈S∧v=X i z)
    (ξ:Ambient n):
    SemialgebraicComplexity ((wallZeroBudgetPoly k n d).eval D) {z∈S|∃i,⟪ξ,X i z⟫_ℝ=0}:=by
  let L:Fin n→MvPolynomial (Fin (k+n)) ℝ:=fun i=>MvPolynomial.C (ξ i)
  let R:Fin n→MvPolynomial (Fin (k+n)) ℝ:=fun i=>MvPolynomial.X (Fin.natAdd k i)
  let Q:=cadInnerProductPolynomial L R
  have hQ:Q.totalDegree≤2:=cadInnerProductPolynomial_degree _ _ (by intro i;simp [L]) (by intro i;simp [R])
  have hQe:∀z:Ambient k,∀v:Ambient n,saEval Q (concatAmbient z v)=⟪ξ,v⟫_ℝ:=by
    intro z v
    rw [cadInnerProductPolynomial_eval]
    congr 1
    · ext i;simp [cadVectorEval,L,saEval]
    · ext i;simp [cadVectorEval,R,saEval,concatAmbient]
  have hE:∀i:Fin d,∃B:SAExpr k,
      B.size≤cadExistBlockBudget k n (D+2)∧B.degree≤cadExistBlockBudget k n (D+2)∧
      ∀z,B.holds z↔z∈S∧⟪ξ,X i z⟫_ℝ=0:=by
    intro i
    let F:SAExpr (k+n):=.conj (A i) (.eqZero Q)
    have hFS:F.size≤D+2:=by simp [F,SAExpr.size];have h:=hAS i;omega
    have hFD:F.degree≤D+2:=by simp only [F,SAExpr.degree,max_le_iff];have h:=hAD i;omega
    obtain ⟨B,hBS,hBD,hB⟩:=actual_cad_quantitative_block_existential F hFS hFD
    refine ⟨B,hBS,hBD,?_⟩
    intro z
    rw [hB]
    have hE:∀v:Ambient n,F.holds (concatAmbient z v)↔(z∈S∧v=X i z)∧⟪ξ,v⟫_ℝ=0:=by
      intro v
      change (A i).holds _∧saEval Q _=0↔_
      rw [hA,hQe]
    simp_rw [hE]
    constructor
    · rintro ⟨v,⟨hz,rfl⟩,hv⟩
      exact ⟨hz,hv⟩
    · intro h
      exact ⟨X i z,⟨h.1,rfl⟩,h.2⟩
  choose B hBS hBD hB using hE
  let F:List (SAExpr k):=Finset.univ.toList.map B
  let C:=SAExpr.orList F
  have hBound:=SAExpr.orList_bound F (S:=cadExistBlockBudget k n (D+2)) (D:=cadExistBlockBudget k n (D+2))
    (fun b hb=>by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hb;exact ⟨hBS i,hBD i⟩)
  have hDegree:C.degree≤1+d*(cadExistBlockBudget k n (D+2)+1):=by
    have H:=hBound.2
    have hN:F.length=d:=by simp [F]
    by_cases hd:d=0
    · have hEmpty:F=[]:=List.length_eq_zero_iff.mp (by omega)
      simp [C,hEmpty,SAExpr.orList,SAExpr.degree]
    · exact H.trans (by nlinarith [Nat.mul_le_mul_right (cadExistBlockBudget k n (D+2)+1) (show 1≤d by omega)])
  have hBudget:(wallZeroBudgetPoly k n d).eval D=1+d*(cadExistBlockBudget k n (D+2)+1):=by
    simp [wallZeroBudgetPoly,Polynomial.eval_comp,cadExistBlockBudgetPoly_eval]
  rw [hBudget]
  refine ⟨C,by simpa [C,F] using hBound.1,hDegree,?_⟩
  ext z
  change (SAExpr.orList F).holds z↔_
  rw [SAExpr.orList_exact]
  simp [F,hB]

end
end R604
