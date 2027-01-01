module
public import R604.ActualFiberDerivativeSemialgebraic

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadComplexPowerPair (n:ℕ):ℕ→MvPolynomial (Fin (n+2)) ℝ×MvPolynomial (Fin (n+2)) ℝ
  | 0=>(1,0)
  | k+1=>let z:=cadComplexPowerPair n k
    (z.1*cadTupleVar (n:=n) (k:=2) 0-z.2*cadTupleVar (n:=n) (k:=2) 1,
     z.1*cadTupleVar (n:=n) (k:=2) 1+z.2*cadTupleVar (n:=n) (k:=2) 0)

theorem cadComplexPowerPair_eval (n k:ℕ)(y:Ambient n)(r s:ℝ):
    saEval (cadComplexPowerPair n k).1 (cadTuplePoint y ![r,s])=((⟨r,s⟩:ℂ)^k).re∧
    saEval (cadComplexPowerPair n k).2 (cadTuplePoint y ![r,s])=((⟨r,s⟩:ℂ)^k).im:=by
  induction k with
  | zero=>simp [cadComplexPowerPair,saEval]
  | succ k ih=>
    simp only [cadComplexPowerPair,pow_succ,Complex.mul_re,Complex.mul_im]
    change (MvPolynomial.eval _ (_-_)=_)∧(MvPolynomial.eval _ (_+_)=_)
    rw [map_sub,map_add,map_mul,map_mul,map_mul,map_mul]
    change saEval (cadComplexPowerPair n k).1 _*saEval (cadTupleVar (n:=n) (k:=2) 0) _-
        saEval (cadComplexPowerPair n k).2 _*saEval (cadTupleVar (n:=n) (k:=2) 1) _=_∧_
    simp only [saEval,cadTupleVar,MvPolynomial.eval_X,cadTuplePoint_suffix] at ih ⊢
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem cadComplexPowerPair_degree (n k:ℕ):
    (cadComplexPowerPair n k).1.totalDegree≤k∧(cadComplexPowerPair n k).2.totalDegree≤k:=by
  induction k with
  | zero=>simp [cadComplexPowerPair]
  | succ k ih=>
    simp only [cadComplexPowerPair]
    constructor
    · apply (MvPolynomial.totalDegree_sub _ _).trans
      exact max_le ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih.1 (cadTupleVar_degree _)))
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih.2 (cadTupleVar_degree _)))
    · apply (MvPolynomial.totalDegree_add _ _).trans
      exact max_le ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih.1 (cadTupleVar_degree _)))
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih.2 (cadTupleVar_degree _)))

end
end R604
