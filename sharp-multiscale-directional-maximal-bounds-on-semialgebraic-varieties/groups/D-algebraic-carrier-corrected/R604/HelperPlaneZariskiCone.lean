module
public import R604.PublicPaperVocabulary
public import R604.HelperPlaneZariskiClosure
public import R604.ActualPlaneSlopeCarrierGraph
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def actualRealCone {n:ℕ}(S:Set (Ambient n)):Prop:=∀ x∈S,∀c:ℝ,c•x∈S

theorem actualAffineZariskiClosure_cone {n:ℕ}{S:Set (Ambient n)}(hS:actualRealCone S):
    actualRealCone (actualAffineZariskiClosure S):=by
  intro x hx c p hp
  let F:Fin n→MvPolynomial (Fin n) ℝ:=fun i=>MvPolynomial.C c * X i
  have hF:∀y:Ambient n,saPolynomialMap F y=c•y:=by
    intro y
    ext i
    simp [saPolynomialMap,F,saEval,PiLp.smul_apply]
  have hEval:∀y:Ambient n,saEval (saPolynomialSubst F p) y=saEval p (c•y):=by
    intro y; rw [saPolynomialSubst_eval,hF]
  rw [←hEval]
  apply hx
  intro y hy
  rw [hEval]
  exact hp _ (hS _ hy c)

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualProjectiveZariskiCone

theorem actualCone_homogeneous_component {n:ℕ}{S:Set (Ambient n)}(hS:actualRealCone S)
    (p:MvPolynomial (Fin n) ℝ)(hp:∀y∈S,saEval p y=0)(d:ℕ):
    ∀y∈S,saEval (homogeneousComponent d p) y=0:=by
  intro y hy
  let Q:Polynomial ℝ:=∑ i∈Finset.range (p.totalDegree+1),
    Polynomial.C (saEval (homogeneousComponent i p) y)*Polynomial.X^i
  have hQ:∀r:ℝ,Q.eval r=0:=by
    intro r
    have H:=hp _ (hS _ hy r)
    rw [←MvPolynomial.sum_homogeneousComponent p] at H
    simp only [saEval,map_sum] at H
    change (Polynomial.evalRingHom r) Q=0
    simp only [Q,map_sum,map_mul,map_pow,Polynomial.eval_C,Polynomial.eval_X]
    rw [←H]
    apply Finset.sum_congr rfl
    intro i hi
    change _ = MvPolynomial.eval (r • (fun i=>y i)) (homogeneousComponent i p)
    rw [(homogeneousComponent_isHomogeneous i p).eval_smul]
    simp [saEval,mul_comm]
  have h0:Q=0:=by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact Set.infinite_univ.mono fun r _=>hQ r
  by_cases hd:d<p.totalDegree+1
  · have H:=congrArg (fun Q:Polynomial ℝ=>Q.coeff d) h0
    simpa [Q,Polynomial.coeff_sum,Polynomial.coeff_C_mul_X_pow,Finset.mem_range,hd] using H
  · rw [homogeneousComponent_eq_zero d p (by omega:p.totalDegree<d)]
    simp [saEval]

theorem actualProjectiveZariskiCone_eq {n:ℕ}{S:Set (Ambient n)}(hS:actualRealCone S):
    actualProjectiveZariskiCone S=actualAffineZariskiClosure S:=by
  ext x
  constructor
  · intro hx p hp
    rw [←MvPolynomial.sum_homogeneousComponent p]
    simp only [saEval,map_sum]
    exact Finset.sum_eq_zero fun i _=>hx _ i (homogeneousComponent_isHomogeneous i p)
      (actualCone_homogeneous_component hS p hp i)
  · intro hx p d hd hp
    exact hx p hp

end
end R604
