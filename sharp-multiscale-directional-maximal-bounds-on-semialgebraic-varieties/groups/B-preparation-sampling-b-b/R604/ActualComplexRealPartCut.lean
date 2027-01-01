module
public import R604.ActualComplexRootCutFormula

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadComplexRealPartCut {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(y:Ambient n):Finset ℝ:=
  ((parameterPolynomialSpecialize (splitLastPolynomial p) y).map Complex.ofRealHom).roots.toFinset.image Complex.re

theorem cadComplexRealPartCut_card {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D)(y:Ambient n):
    (cadComplexRealPartCut p y).card≤D:=by
  unfold cadComplexRealPartCut
  exact Finset.card_image_le.trans (Multiset.toFinset_card_le _ |>.trans (Polynomial.card_roots' _ |>.trans
      (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans ((splitLastPolynomial_natDegree p).trans hD)))))

def cadComplexRealPartFormula {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D):SAExpr (n+1):=
  cadExistsFormula (cadComplexRootFormula (D:=D) p) (cadComplexRootFormula_bound p hD).1 (cadComplexRootFormula_bound p hD).2

theorem cadComplexRealPartFormula_bound {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D):
    (cadComplexRealPartFormula p hD).size≤cadQEBudget (n+1) (2*(D+1)+6)∧
    (cadComplexRealPartFormula p hD).degree≤cadQEBudget (n+1) (2*(D+1)+6):=cadExistsFormula_bound _ _ _

theorem cadComplexRealPartFormula_exact {n D:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hD:p.totalDegree≤D)(y:Ambient n)(r:ℝ):
    (cadComplexRealPartFormula p hD).holds (concatAmbient y (scalarPoint r))↔r∈cadComplexRealPartCut p y:=by
  have he:concatAmbient y (scalarPoint r)=cadTuplePoint y ![r]:=by
    unfold cadTuplePoint
    congr 1
    ext i
    fin_cases i
    rfl
  rw [he]
  unfold cadComplexRealPartFormula
  rw [cadExistsFormula_exact]
  unfold cadComplexRealPartCut
  simp only [Finset.mem_image,Multiset.mem_toFinset]
  constructor
  · rintro ⟨s,hs⟩
    rw [cadTuplePoint_append] at hs
    have hV:Fin.lastCases s (![r]:Fin 1→ℝ)=![r,s]:=by funext i;fin_cases i <;> rfl
    rw [hV,cadComplexRootFormula_exact p hD] at hs
    exact ⟨⟨r,s⟩,hs,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z.im,?_⟩
    rw [cadTuplePoint_append]
    have hV:Fin.lastCases z.im (![z.re]:Fin 1→ℝ)=![z.re,z.im]:=by funext i;fin_cases i <;> rfl
    rw [hV,cadComplexRootFormula_exact p hD]
    exact hz

end
end R604
