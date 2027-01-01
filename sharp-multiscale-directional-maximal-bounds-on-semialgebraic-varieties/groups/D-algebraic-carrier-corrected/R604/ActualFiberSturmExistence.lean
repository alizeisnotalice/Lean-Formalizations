module
public import R604.ActualTarskiDegree

@[expose] public section
namespace R604
open Polynomial Set
noncomputable section

def trueFiberExpr {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):SAExpr 1:=
  a.subst (scalarFiberPolynomials y)

theorem trueFiberExpr_evaluation {n:ℕ}(a:SAExpr (n+1))(y:Ambient n)(t:ℝ):
    (trueFiberExpr a y).holds (scalarPoint t)↔
      a.holds (concatAmbient y (scalarPoint t)):=by
  rw [trueFiberExpr,SAExpr.subst_holds,scalarFiberPolynomials_map]

theorem trueFiberExpr_size {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):
    (trueFiberExpr a y).size=a.size:=
  SAExpr.subst_size _ _

theorem trueFiberExpr_degree {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):
    (trueFiberExpr a y).degree≤a.degree:=by
  simpa [trueFiberExpr] using
    SAExpr.subst_degree (scalarFiberPolynomials (m:=1) y) (scalarFiberPolynomials_degree y) a

theorem trueFiberExpr_sample_card {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):
    (trueFiberExpr a y).realSample.card≤2*a.size*a.degree+2:=by
  have h:=(trueFiberExpr a y).realSample_card
  rw [trueFiberExpr_size] at h
  exact h.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left (2*a.size) (trueFiberExpr_degree a y)) 2)

theorem trueFiberExpr_query_degree {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):
    queryDegreeBound (trueFiberExpr a y).finiteSignQueries (2*a.size*a.degree):=by
  apply queryDegree_mono (finiteSignQueries_degree _)
  rw [trueFiberExpr_size]
  exact Nat.mul_le_mul_left _ (trueFiberExpr_degree a y)

/-- Genuine arbitrary parameter specialization of one-variable
quantifier elimination at the level of scalar signed Sturm tests.
The number of sampled points and degrees are uniform; the bound for
the number of distinct parameter partitions remains an open obligation. -/
theorem actual_fiber_sturm_exists {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):
    (∃t:ℝ,a.holds (concatAmbient y (scalarPoint t)))↔
    let A:=trueFiberExpr a y
    let p:=mvToUnivariate A.cutPolynomial
    A.holds (scalarPoint (p.cauchyBound:ℝ)) ∨
    A.holds (scalarPoint (-(p.cauchyBound:ℝ))) ∨
    0<sturmBooleanCount p A.finiteSignQueries ∨
    0<sturmBooleanCount p.derivative A.finiteSignQueries:=by
  simp_rw [←trueFiberExpr_evaluation]
  exact actual_sturm_boolean_existence _

end
end R604
