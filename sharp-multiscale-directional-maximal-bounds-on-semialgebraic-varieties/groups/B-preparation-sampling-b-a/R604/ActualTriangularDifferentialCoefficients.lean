module
public import R604.ActualPolynomialFullDifferential

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem cadPrefix_differential_pair {n:ℕ}(j:Fin n)(p:MvPolynomial (Fin (j.val+1)) ℝ)(x v:Ambient n):
    fderiv ℝ (saEval (cadFullPrefixPolynomial j p)) x v=
      fderiv ℝ (cadFullPolynomialPairEval p) (cadPrefixBefore j x,x j) (cadPrefixBefore j v,v j):=by
  let L:Ambient n→L[ℝ](Ambient j.val×ℝ):=(cadPrefixBeforeCLM j).prod (ambientCoordCLM j)
  have hEq:saEval (cadFullPrefixPolynomial j p)=cadFullPolynomialPairEval p ∘ L:=by
    funext w
    exact cadFullPrefixPolynomial_eval j p w
  rw [hEq]
  have hD:HasFDerivAt (cadFullPolynomialPairEval p ∘ L)
      ((fderiv ℝ (cadFullPolynomialPairEval p) (L x)).comp L) x:=
    (cadFullPolynomialPairEval_analytic p (L x)).differentiableAt.hasFDerivAt.comp x L.hasFDerivAt
  rw [hD.fderiv]
  rfl

theorem cadPrefixBefore_unit_zero {n:ℕ}(j i:Fin n)(h:j.val ≤ i.val):
    cadPrefixBefore j (ambientCoordinateUnit i)=0:=by
  ext k
  change ambientCoordinateUnit i ⟨k.val,k.isLt.trans j.isLt⟩=0
  rw [ambientCoordinateUnit_eval,if_neg]
  intro H
  have HH:=congrArg Fin.val H
  change k.val=i.val at HH
  have hk:=k.isLt
  omega

theorem cadPrefix_differential_above {n:ℕ}(j i:Fin n)(p:MvPolynomial (Fin (j.val+1)) ℝ)(x:Ambient n)
    (h:j.val < i.val):saEval (MvPolynomial.pderiv i (cadFullPrefixPolynomial j p)) x=0:=by
  rw [←saEval_differential_unit,cadPrefix_differential_pair,cadPrefixBefore_unit_zero j i h.le,
    ambientCoordinateUnit_eval,if_neg (by intro eq;subst i;omega)]
  change (fderiv ℝ (cadFullPolynomialPairEval p) _) 0=0
  exact map_zero _

theorem cadPrefix_differential_diagonal {n:ℕ}(j:Fin n)(p:MvPolynomial (Fin (j.val+1)) ℝ)(x:Ambient n):
    saEval (MvPolynomial.pderiv j (cadFullPrefixPolynomial j p)) x=
      saEval (cadFullPrefixPolynomial j (cadLastDerivativeAtom p)) x:=by
  rw [←saEval_differential_unit,cadPrefix_differential_pair,cadPrefixBefore_unit_zero j j le_rfl,
    ambientCoordinateUnit_eval,if_pos rfl,cadFullPolynomialPairEval_vertical,cadFullPrefixDerivative_eval]
  rfl

end
end R604
