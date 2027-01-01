module
public import R604.ActualAlgebraicLogDerivative

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def mvToBivariate:MvPolynomial (Fin 2) ℝ→+*RealBivariate:=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) (fun i=>if i=0 then Polynomial.C Polynomial.X else Polynomial.X)

def bivariateToMv:RealBivariate→+*MvPolynomial (Fin 2) ℝ:=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

theorem bivariateToMv_mvToBivariate: bivariateToMv.comp mvToBivariate=RingHom.id _:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [mvToBivariate,bivariateToMv]
  · intro i
    fin_cases i <;> simp [mvToBivariate,bivariateToMv]

theorem mvToBivariate_injective:Function.Injective mvToBivariate:=by
  intro p q h
  have H:=congrArg bivariateToMv h
  have hp:=congrArg (fun f: MvPolynomial (Fin 2) ℝ→+*MvPolynomial (Fin 2) ℝ=>f p) bivariateToMv_mvToBivariate
  have hq:=congrArg (fun f: MvPolynomial (Fin 2) ℝ→+*MvPolynomial (Fin 2) ℝ=>f q) bivariateToMv_mvToBivariate
  exact hp.symm.trans (H.trans hq)

theorem mvToBivariate_constant (r:ℝ):bivariateDegreeLE (mvToBivariate (MvPolynomial.C r)) 0:=by
  constructor
  · simp [mvToBivariate]
  · intro i
    simp [mvToBivariate,Polynomial.coeff_C]
    split_ifs <;> simp

theorem mvToBivariate_variable (i:Fin 2):bivariateDegreeLE (mvToBivariate (MvPolynomial.X i)) 1:=by
  fin_cases i
  · constructor
    · simp [mvToBivariate]
    · intro i;change ((mvToBivariate (MvPolynomial.X 0)).coeff i).natDegree≤1;rw [show mvToBivariate (MvPolynomial.X 0)=Polynomial.C (Polynomial.X:Polynomial ℝ) by simp [mvToBivariate],Polynomial.coeff_C]
      split_ifs <;> simp
  · constructor
    · simp [mvToBivariate]
    · intro i;change ((mvToBivariate (MvPolynomial.X 1)).coeff i).natDegree≤1;rw [show mvToBivariate (MvPolynomial.X 1)=(Polynomial.X:RealBivariate) by simp [mvToBivariate],Polynomial.coeff_X]
      split_ifs <;> simp

theorem bivariateDegreeLE_pow {p:RealBivariate}{M:ℕ}(hp:bivariateDegreeLE p M)(k:ℕ):
    bivariateDegreeLE (p^k) (k*M):=by
  induction k with
  | zero=>constructor
          · simp
          · intro i;by_cases h:i=0 <;> simp [Polynomial.coeff_one,h]
  | succ k ih=>rw [pow_succ,Nat.succ_mul];exact bivariateDegreeLE_mul ih hp

theorem mvToBivariate_monomial (s:Fin 2→₀ℕ)(r:ℝ):
    bivariateDegreeLE (mvToBivariate (MvPolynomial.monomial s r)) (s.sum fun _ j=>j):=by
  rw [MvPolynomial.monomial_eq, map_mul]
  unfold Finsupp.prod
  rw [map_prod]
  let F:=fun i:Fin 2=>(mvToBivariate (MvPolynomial.X i))^(s i)
  have h:∀T:Finset (Fin 2),bivariateDegreeLE (∏i∈T,F i) (∑i∈T,s i):=by
    intro T
    induction T using Finset.induction_on with
    | empty=>constructor
             · simp
             · intro i;by_cases h:i=0 <;> simp [Polynomial.coeff_one,h]
    | insert i T hi ih=>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact bivariateDegreeLE_mul (by simpa [F] using bivariateDegreeLE_pow (mvToBivariate_variable i) (s i)) ih
  simp only [map_pow]
  exact (by simpa [F,Finsupp.sum] using bivariateDegreeLE_mul (mvToBivariate_constant r) (h s.support))

theorem mvToBivariate_degree (p:MvPolynomial (Fin 2) ℝ):
    bivariateDegreeLE (mvToBivariate p) p.totalDegree:=by
  nth_rw 1 [p.as_sum]
  rw [map_sum]
  have H:∀T⊆p.support,bivariateDegreeLE (∑s∈T,mvToBivariate (MvPolynomial.monomial s (p.coeff s))) p.totalDegree:=by
    intro T
    induction T using Finset.induction_on with
    | empty=>intro _;simp [bivariateDegreeLE]
    | insert s T hs ih=>
      intro hT
      rw [Finset.sum_insert hs]
      have H₁:=bivariateDegreeLE_mono (mvToBivariate_monomial s (p.coeff s)) (MvPolynomial.le_totalDegree (hT (Finset.mem_insert_self _ _)))
      have H₂:=ih (fun t ht=>hT (Finset.mem_insert_of_mem ht))
      simpa using bivariateDegreeLE_add H₁ H₂
  exact H p.support Finset.Subset.rfl

theorem mvToBivariate_eval (p:MvPolynomial (Fin 2) ℝ)(t y:ℝ):
    bivariateEval (mvToBivariate p) t y=MvPolynomial.eval (fun i=>if i=0 then t else y) p:=by
  let φ:RealBivariate→+*ℝ:=(Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom t))
  have H:φ.comp mvToBivariate=MvPolynomial.eval (fun i=>if i=0 then t else y):=by
    apply MvPolynomial.ringHom_ext
    · intro r;simp [φ,mvToBivariate]
    · intro i;fin_cases i <;> simp [φ,mvToBivariate]
  exact DFunLike.congr_fun H p

end
end R604
