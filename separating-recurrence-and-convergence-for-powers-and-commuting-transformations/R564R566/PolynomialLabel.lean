module
public import R564R566.Direction
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset

namespace PTZ.R564R566
variable {d : ℕ} {K : Type*} [CommRing K]

theorem esymm_eval_eq (k : ℕ) (x : Fin d→K) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin d) K k) = elemSym k x := by
  simp [MvPolynomial.esymm,elemSym]

theorem pderiv_prod_absent (U : Finset (Fin d)) (i : Fin d) (hi : i∉U) :
    MvPolynomial.pderiv i (∏ j∈U,(MvPolynomial.X j : MvPolynomial (Fin d) K)) = 0 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert j U hj ih =>
    have hi' : i∉U := fun h=>hi (mem_insert_of_mem h)
    have hji : j≠i := fun h=>hi (h ▸ mem_insert_self j U)
    rw [prod_insert hj,MvPolynomial.pderiv_mul,ih hi',MvPolynomial.pderiv_X_of_ne hji]
    simp

theorem pderiv_prod_squarefree (U : Finset (Fin d)) (i : Fin d) :
    MvPolynomial.pderiv i (∏ j∈U,(MvPolynomial.X j : MvPolynomial (Fin d) K)) =
      if i∈U then ∏ j∈U.erase i,MvPolynomial.X j else 0 := by
  classical
  by_cases hi : i∈U
  · rw [if_pos hi,←mul_prod_erase U (fun j => (MvPolynomial.X j : MvPolynomial (Fin d) K)) hi,
      MvPolynomial.pderiv_mul,pderiv_prod_absent (U.erase i) i (by simp),MvPolynomial.pderiv_X_self]
    simp
  · simpa [hi] using (pderiv_prod_absent (K:=K) U i hi)

theorem esymm_gradient_eval_eq (k : ℕ) (x : Fin d→K) (i : Fin d) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin d) K k)) =
      elemGrad k x i := by
  classical
  unfold MvPolynomial.esymm elemGrad
  rw [map_sum]
  simp_rw [MvPolynomial.eval_sum,pderiv_prod_squarefree]
  apply sum_congr rfl
  intro U hU; split_ifs <;> simp

end PTZ.R564R566
