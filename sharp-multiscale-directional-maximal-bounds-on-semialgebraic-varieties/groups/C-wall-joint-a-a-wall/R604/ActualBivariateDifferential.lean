module
public import R604.ActualBivariateBranchFixed
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def bivariateDX (p:RealBivariate):RealBivariate:=Bivariate.swap ((Bivariate.swap p).derivative)

def bivariateDY (p:RealBivariate):RealBivariate:=p.derivative

theorem bivariateDX_coeff (p:RealBivariate)(i:ℕ):
    (bivariateDX p).coeff i=(p.coeff i).derivative:=by
  ext j
  rw [bivariateDX,bivariate_swap_coeff,Polynomial.coeff_derivative,Polynomial.coeff_derivative]
  -- coerce coefficient multiplication by the natural index
  rw [show ((j:Polynomial ℝ)+1)=Polynomial.C ((j:ℝ)+1) by simp,coeff_mul_C,bivariate_swap_coeff]

theorem bivariateDX_add (p q:RealBivariate):bivariateDX (p+q)=bivariateDX p+bivariateDX q:=by
  unfold bivariateDX
  rw [map_add,Polynomial.derivative_add,map_add]

theorem bivariateDX_monomial (n:ℕ)(p:Polynomial ℝ):
    bivariateDX (monomial n p)=monomial n p.derivative:=by
  ext i j
  rw [bivariateDX_coeff]
  by_cases h:n=i
  · subst i;simp
  · rw [coeff_monomial];simp [h,eq_comm]

theorem bivariateEval_monomial (n:ℕ)(a:Polynomial ℝ)(t y:ℝ):
    bivariateEval (monomial n a) t y=a.eval t*y^n:=by
  rw [bivariateEval,bivariateAt,Polynomial.map_monomial,Polynomial.eval_monomial]
  rfl

/-- Actual implicit differentiation along any differentiable
physical graph, including vanishing powers and all real
coefficients. -/
theorem bivariateEval_hasDerivAt (p:RealBivariate){g:ℝ→ℝ}{t dg:ℝ}
    (hg:HasDerivAt g dg t):
    HasDerivAt (fun x=>bivariateEval p x (g x))
      (bivariateEval (bivariateDX p) t (g t)+bivariateEval (bivariateDY p) t (g t)*dg) t:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    simp_rw [bivariateEval_add,bivariateDX_add,bivariateDY,derivative_add,bivariateEval_add]
    convert hp.add hq using 1
    unfold bivariateDY
    ring
  | monomial n a=>
    simp_rw [bivariateEval_monomial]
    rw [bivariateDX_monomial,bivariateDY,Polynomial.derivative_monomial,bivariateEval_monomial,bivariateEval_monomial]
    have H:HasDerivAt (fun x=>a.eval x*g x^n)
      (a.derivative.eval t*g t^n+a.eval t*((n:ℝ)*g t^(n-1)*dg)) t:=
      (a.hasDerivAt t).mul (hg.pow n)
    convert H using 1
    simp
    ring

theorem bivariateDX_degree {p:RealBivariate}{M:ℕ}(hp:bivariateDegreeLE p M):
    bivariateDegreeLE (bivariateDX p) M:=by
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [bivariateDX_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt hi),derivative_zero]
  · intro i
    rw [bivariateDX_coeff]
    exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _) |>.trans (hp.2 i)

theorem bivariateDY_degree {p:RealBivariate}{M:ℕ}(hp:bivariateDegreeLE p M):
    bivariateDegreeLE (bivariateDY p) M:=by
  constructor
  · exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _) |>.trans hp.1
  · intro i
    rw [bivariateDY,Polynomial.coeff_derivative]
    exact (Polynomial.natDegree_mul_le).trans (by simpa using hp.2 (i+1))

theorem bivariate_implicit_derivative {p:RealBivariate}{g:ℝ→ℝ}{t dg:ℝ}
    (hg:HasDerivAt g dg t)(hRoot:∀ᶠ x in 𝓝 t,bivariateEval p x (g x)=0):
    bivariateEval (bivariateDX p) t (g t)+bivariateEval (bivariateDY p) t (g t)*dg=0:=by
  have H:HasDerivAt (fun x=>bivariateEval p x (g x)) 0 t:=(hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hRoot
  exact (bivariateEval_hasDerivAt p hg).unique H

end
end R604
