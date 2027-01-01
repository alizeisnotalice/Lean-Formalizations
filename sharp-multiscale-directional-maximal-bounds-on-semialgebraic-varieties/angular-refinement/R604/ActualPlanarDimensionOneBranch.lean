module
public import R604.ActualPlanarCurveBranchCount

@[expose] public section
namespace R604
open Set
noncomputable section

theorem actual_dimLE_emptyInterior {Y:Set (Ambient 2)}(hDim:realDimensionLE Y 1):
    interior Y=∅:=by
  have hNo:=hDim 2 (by norm_num)
  have hE:coordinateProjection (Function.Embedding.refl (Fin 2))=id:=by
    funext x
    ext i
    rfl
  by_contra h
  have hPos:(interior Y).Nonempty:=Set.nonempty_iff_ne_empty.mpr h
  apply hNo
  exact ⟨Function.Embedding.refl _,by simpa [hE] using hPos⟩

def planarCurveLinearConstant (D:ℕ):ℕ:=planarCurveBranchBudget D 1

theorem planarCurveBranchBudget_linear (D L:ℕ)(hL:1≤L):
    planarCurveBranchBudget D L≤planarCurveLinearConstant D * L:=by
  let M:=D^2+D
  unfold planarCurveLinearConstant planarCurveBranchBudget
  change (M+1+factorRootContinuationBudget M D)*
    (2*(factorRootContinuationBudget M D+(2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(2*M*L)+1) +
      2*((D+3)*(D+L)+1))≤_
  have h1:factorRootContinuationBudget M D+(2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(2*M*L)+1≤
      (factorRootContinuationBudget M D+(2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(2*M*1)+1)*L:=by
    calc
      _≤(factorRootContinuationBudget M D+(2*M)*M+(2*M)^2*(2*M^2))*L+(2*M)*(2*M*L)+1*L:=
        Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) le_rfl) (by simpa using hL)
      _=_:=by ring
  have h2:(D+3)*(D+L)+1≤((D+3)*(D+1)+1)*L:=by
    calc
      _≤(D+3)*(D*L+L)+1*L:=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _))
          (by simpa using hL)
      _=_:=by ring
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left 2 h1) (Nat.mul_le_mul_left 2 h2))).trans_eq (by ring)

/-- Literal dimension ≤ 1 in ambient 2, with an explicit polynomial
constant independent of wall degree and the exact L^1 factor. -/
theorem actual_planar_dimensionOne_branch_count {Y:Set (Ambient 2)}{D L:ℕ}
    (hY:SemialgebraicComplexity D Y)(hDim:realDimensionLE Y 1)
    (Q:MvPolynomial (Fin 2) ℝ)(hQ:Q.totalDegree≤L)(hL:1≤L):
    let Z:={z∈Y|saEval Q z≠0}
    Finite (actualTopologicalComponents Z)∧
      Nat.card (actualTopologicalComponents Z)≤planarCurveLinearConstant D * L:=by
  have H:=actual_planar_curve_branch_count hY (actual_dimLE_emptyInterior hDim) Q hQ
  exact ⟨H.1,H.2.trans (planarCurveBranchBudget_linear D L hL)⟩

end
end R604
