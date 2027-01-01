module
public import R604.ActualCADTupleCoordinates

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadDerivativeMatrix {n:ℕ}(a:SAExpr (n+2)):SAExpr (n+7):=
  let t:=cadTupleVar (n:=n) (k:=7) 0
  let u:=cadTupleVar (n:=n) (k:=7) 1
  let h:=cadTupleVar (n:=n) (k:=7) 2
  let eps:=cadTupleVar (n:=n) (k:=7) 3
  let delta:=cadTupleVar (n:=n) (k:=7) 4
  let s:=cadTupleVar (n:=n) (k:=7) 5
  let z:=cadTupleVar (n:=n) (k:=7) 6
  .disj (.neg (.conj (a.subst (cadTupleSelect ![5,6]))
    (.conj (.gtZero ((s-t)^2)) (.gtZero (delta^2-(s-t)^2)))))
    (.gtZero (eps^2*(s-t)^2-(z-u-h*(s-t))^2))

theorem cadDerivativeMatrix_exact {n:ℕ}(a:SAExpr (n+2))(y:Ambient n)(v:Fin 7→ℝ):
    (cadDerivativeMatrix a).holds (cadTuplePoint y v)↔
      ((a.holds (cadTuplePoint y ![v 5,v 6])∧0<(v 5-v 0)^2∧(v 5-v 0)^2<(v 4)^2)→
        (v 6-v 1-v 2*(v 5-v 0))^2<(v 3)^2*(v 5-v 0)^2):=by
  unfold cadDerivativeMatrix
  simp only [SAExpr.holds,cadTupleSelectExpr_exact]
  change (¬(a.holds (cadTuplePoint y (v∘![5,6]))∧0<saEval _ _∧0<saEval _ _)∨0<saEval _ _)↔_
  have he:v∘(![5,6]:Fin 2→Fin 7)=![v 5,v 6]:=by funext i;fin_cases i <;> rfl
  rw [he]
  simp only [saEval,map_sub,map_mul,map_pow,cadTupleVar,MvPolynomial.eval_X,cadTuplePoint_suffix,sub_pos]
  tauto

theorem cadDerivativeMatrix_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):
    (cadDerivativeMatrix a).size≤D+12∧(cadDerivativeMatrix a).degree≤max D 4:=by
  unfold cadDerivativeMatrix
  simp only [SAExpr.size,SAExpr.degree,SAExpr.subst_size,max_le_iff]
  refine ⟨by omega,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · exact ((a.subst_degree (cadTupleSelect ![5,6]) (L:=1) (cadTupleSelect_degree _)).trans (by simpa using hD)).trans (le_max_left _ _)
  · apply (MvPolynomial.totalDegree_pow _ _).trans
    have h:=MvPolynomial.totalDegree_sub (cadTupleVar (n:=n) (k:=7) 5) (cadTupleVar (n:=n) (k:=7) 0)
    have H2:(cadTupleVar (n:=n) (k:=7) 5-cadTupleVar (n:=n) (k:=7) 0).totalDegree≤1:=
      h.trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))
    exact (Nat.mul_le_mul_left _ H2).trans (by omega)
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (cadTupleVar_degree _)).trans (by omega))
    · exact (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ ((MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _)))).trans (by omega))
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      have H1:((cadTupleVar (n:=n) (k:=7) 3)^2).totalDegree≤2:=(MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (cadTupleVar_degree _))
      have H2:((cadTupleVar (n:=n) (k:=7) 5-cadTupleVar (n:=n) (k:=7) 0)^2).totalDegree≤2:=
        (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))))
      omega
    · apply (MvPolynomial.totalDegree_pow _ _).trans
      have H1:(cadTupleVar (n:=n) (k:=7) 6-cadTupleVar (n:=n) (k:=7) 1).totalDegree≤1:=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))
      have H2:(cadTupleVar (n:=n) (k:=7) 2*(cadTupleVar (n:=n) (k:=7) 5-cadTupleVar (n:=n) (k:=7) 0)).totalDegree≤2:=
        (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (cadTupleVar_degree _) ((MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))))
      exact (Nat.mul_le_mul_left _ ((MvPolynomial.totalDegree_sub _ _).trans (max_le (H1.trans (by omega)) H2))).trans (by omega)

end
end R604
