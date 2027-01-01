module
public import R604.ActualThomEncoding

@[expose] public section
namespace R604
open Set Polynomial
open scoped Topology
noncomputable section

/-- Actual fixed-degree polynomial in the last variable, with
multivariable polynomial coefficients in the parameters. -/
def parameterPolynomial {n M:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (y:Ambient n):Polynomial ℝ:=
  ∑j:Fin (M+1),Polynomial.C (saEval (A j) y)*Polynomial.X^j.val

theorem parameterPolynomial_degree {n M:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (y:Ambient n):(parameterPolynomial A y).natDegree≤M:=by
  unfold parameterPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add,Polynomial.natDegree_X_pow]
  omega

/-- Lift an actual coefficient polynomial to the parameter and
last-coordinate ambient space without increasing degree. -/
def liftParameterPolynomial {n:ℕ}(p:MvPolynomial (Fin n) ℝ):MvPolynomial (Fin (n+1)) ℝ:=
  MvPolynomial.rename (Fin.castAdd 1) p

theorem liftParameterPolynomial_eval {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(y:Ambient n)(t:ℝ):
    saEval (liftParameterPolynomial p) (concatAmbient y (scalarPoint t))=saEval p y:=by
  unfold saEval liftParameterPolynomial
  rw [MvPolynomial.eval_rename]
  have h:((fun i => (concatAmbient y (scalarPoint t)) i) ∘ Fin.castAdd 1) = (fun i=>y i):=by
    funext i
    simp [Function.comp_def,concatAmbient]
  rw [h]

theorem lastPolynomial_eval {n:ℕ}(y:Ambient n)(t:ℝ):
    saEval (MvPolynomial.X (Fin.last n)) (concatAmbient y (scalarPoint t))=t:=by
  simp [saEval,concatAmbient,scalarPoint,show Fin.last n=Fin.natAdd n (0:Fin 1) from rfl]

/-- Genuine multivariate polynomial for the i-th scalar derivative,
using the actual descending factorial coefficient, with no auxiliary
root variable or unbounded list of quantified variables. -/
def parameterDerivativePolynomial {n M:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)(i:ℕ):
    MvPolynomial (Fin (n+1)) ℝ:=
  ∑j:Fin (M+1),MvPolynomial.C ((j.val.descFactorial i:ℕ):ℝ)*
    liftParameterPolynomial (A j)*(MvPolynomial.X (Fin.last n))^(j.val-i)

theorem parameterDerivativePolynomial_eval {n M:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (i:ℕ)(y:Ambient n)(t:ℝ):
    saEval (parameterDerivativePolynomial A i) (concatAmbient y (scalarPoint t))=
      (Polynomial.derivative^[i] (parameterPolynomial A y)).eval t:=by
  unfold parameterDerivativePolynomial parameterPolynomial
  rw [Polynomial.iterate_derivative_sum]
  unfold saEval
  rw [map_sum,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.iterate_derivative_C_mul,Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    map_mul,map_pow,MvPolynomial.eval_C,MvPolynomial.eval_X]
  have hLast:(concatAmbient y (scalarPoint t)) (Fin.last n)=t:=by
    simpa [saEval] using lastPolynomial_eval y t
  rw [hLast]
  have HH:=liftParameterPolynomial_eval (A j) y t
  unfold saEval at HH
  rw [HH]
  ring

theorem parameterDerivativePolynomial_degree {n M L:ℕ}(A:Fin (M+1)→MvPolynomial (Fin n) ℝ)
    (hA:∀j,(A j).totalDegree≤L)(i:ℕ):
    (parameterDerivativePolynomial A i).totalDegree≤L+M:=by
  unfold parameterDerivativePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  have hC:(MvPolynomial.C (R:=ℝ) ((j.val.descFactorial i:ℕ):ℝ)*liftParameterPolynomial (A j)).totalDegree≤L:=by
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C,zero_add]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (hA j)
  have hX:((MvPolynomial.X (R:=ℝ) (Fin.last n))^(j.val-i)).totalDegree≤M:=by
    apply (MvPolynomial.totalDegree_pow _ _).trans
    rw [MvPolynomial.totalDegree_X,mul_one]
    omega
  exact Nat.add_le_add hC hX

end
end R604
