module
public import R604.ActualScalarInverse

@[expose] public section
namespace R604
open Set Filter
open scoped Topology
noncomputable section

def inverseAffineVariables (s b:ℝ)(i:Fin 2):MvPolynomial (Fin 2) ℝ:=
    if i=0 then MvPolynomial.C s*MvPolynomial.X 1+MvPolynomial.C b else MvPolynomial.X 0

def inverseAffineBack (s b:ℝ)(i:Fin 2):MvPolynomial (Fin 2) ℝ:=
    if i=0 then MvPolynomial.X 1 else MvPolynomial.C s⁻¹*(MvPolynomial.X 0-MvPolynomial.C b)

theorem inverseAffineVariables_degree (s b:ℝ):
    ∀i,(inverseAffineVariables s b i).totalDegree≤1:=by
  intro i;unfold inverseAffineVariables;split_ifs
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · simp
  · simp

theorem inverseAffine_back_comp {s b:ℝ}(hs:s≠0):
    (saPolynomialSubst (inverseAffineBack s b)).comp (saPolynomialSubst (inverseAffineVariables s b))=RingHom.id _:=by
  apply MvPolynomial.ringHom_ext
  · intro r;simp [saPolynomialSubst]
  · intro i
    fin_cases i <;> simp [saPolynomialSubst,inverseAffineBack,inverseAffineVariables,map_add,map_mul]
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hs,map_one,one_mul]
    ring

def inverseAffinePolynomial (p:MvPolynomial (Fin 2) ℝ)(s b:ℝ):RealBivariate:=
    mvToBivariate (saPolynomialSubst (inverseAffineVariables s b) p)

theorem inverseAffinePolynomial_ne_zero {p:MvPolynomial (Fin 2) ℝ}(hp:p≠0){s b:ℝ}(hs:s≠0):
    inverseAffinePolynomial p s b≠0:=by
  intro h
  have H:=mvToBivariate_injective (h.trans (map_zero _).symm)
  apply hp
  have h' := congrArg (saPolynomialSubst (inverseAffineBack s b)) H
  have Heq:=congrArg (fun f:MvPolynomial (Fin 2) ℝ→+*MvPolynomial (Fin 2) ℝ=>f p) (inverseAffine_back_comp (b:=b) hs)
  exact Heq.symm.trans (h'.trans (map_zero _))

theorem inverseAffinePolynomial_degree {p:MvPolynomial (Fin 2) ℝ}{M:ℕ}(hp:p.totalDegree≤M)(s b:ℝ):
    bivariateDegreeLE (inverseAffinePolynomial p s b) M:=by
  unfold inverseAffinePolynomial
  apply bivariateDegreeLE_mono (mvToBivariate_degree _)
  exact (saPolynomialSubst_degree _ (inverseAffineVariables_degree s b) _).trans (by simpa using hp)

theorem inverseAffinePolynomial_eval (p:MvPolynomial (Fin 2) ℝ)(s b z w:ℝ):
    bivariateEval (inverseAffinePolynomial p s b) z w=saEval p (scalarGraphPoint (s*w+b) z):=by
  unfold inverseAffinePolynomial
  rw [mvToBivariate_eval]
  change saEval (saPolynomialSubst (inverseAffineVariables s b) p) (scalarGraphPoint z w)=_
  rw [saPolynomialSubst_eval]
  congr 1
  ext i
  fin_cases i <;> simp [saPolynomialMap,inverseAffineVariables,scalarGraphPoint,saEval]

end
end R604
