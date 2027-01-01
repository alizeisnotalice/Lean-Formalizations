module
public import R604.ActualTriangularPolynomialFrame

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem mvTotalDegree_finset_sum_le {ι σ:Type*}(T:Finset ι)(p:ι→MvPolynomial σ ℝ)(B:ℕ)
    (h:∀i∈T,(p i).totalDegree≤B):(∑i∈T,p i).totalDegree≤B:=by
  induction T using Finset.induction_on with
  | empty=>simp
  | insert i T hi ih=>
    rw [Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih (fun k hk=>h k (Finset.mem_insert_of_mem hk))))

theorem cadFrameInverseDiagonal_degree {n m B:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(hB:∀j,(eqn j).totalDegree≤B)(j:Fin n):
    (cadFrameInverseDiagonal e eqn j).totalDegree≤1+n*(2*(B+1)):=by
  unfold cadFrameInverseDiagonal
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_X]
  apply Nat.add_le_add_left
  apply (cadCastSuccPolynomial_degree _).trans
  apply (mvTotalDegree_finset_prod_le _ _ (2*(B+1)) ?_).trans
  · apply Nat.mul_le_mul_right
    exact (Finset.card_erase_le).trans ((Finset.card_filter_le _ _).trans_eq (by simp))
  · intro k hk
    exact (cadFullPrefixPolynomial_degree _ _).trans
      ((cadLastDerivativeAtom_degree _).trans (by gcongr; exact hB k))

theorem cadFrameCoefficient_degree {n B:ℕ}(eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)
    (hB:∀j,(eqn j).totalDegree≤B)(j k:Fin n):(cadFrameCoefficient eqn j k).totalDegree≤B:=
  (cadCastSuccPolynomial_degree _).trans ((mvPoly_totalDegree_pderiv_le _ _).trans
    ((cadFullPrefixPolynomial_degree _ _).trans (hB j)))

def cadFrameDegreeStep (n B:ℕ):ℕ:=1+n*(2*(B+1))+B

theorem cadTangentFrameStage_degree {n m B:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(hB:∀j,(eqn j).totalDegree≤B)
    (i:Fin m)(r:ℕ)(j:Fin n):
    (cadTangentFrameStage e eqn i r j).totalDegree≤r*cadFrameDegreeStep n B:=by
  induction r generalizing j with
  | zero=>simp [cadTangentFrameStage]
  | succ r ih=>
    rw [cadTangentFrameStage]
    dsimp only
    split
    · split
      · split <;> simp
      · apply (MvPolynomial.totalDegree_mul _ _).trans
        rw [MvPolynomial.totalDegree_neg]
        have hI:=cadFrameInverseDiagonal_degree e eqn hB j
        have hS:(∑k∈Finset.univ.filter (fun k:Fin n=>k.val < j.val),
            cadFrameCoefficient eqn j k*cadTangentFrameStage e eqn i r k).totalDegree≤B+r*cadFrameDegreeStep n B:=by
          apply mvTotalDegree_finset_sum_le
          intro k hk
          exact (MvPolynomial.totalDegree_mul _ _).trans
            (Nat.add_le_add (cadFrameCoefficient_degree eqn hB j k) (ih k))
        unfold cadFrameDegreeStep at *
        rw [Nat.add_mul,one_mul]
        omega
    · exact (ih j).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem cadTangentFrame_degree {n m B:ℕ}(e:Fin m↪Fin n)
    (eqn:(j:Fin n)→MvPolynomial (Fin (j.val+1)) ℝ)(hB:∀j,(eqn j).totalDegree≤B)
    (i:Fin m)(j:Fin n):(cadTangentFrame e eqn i j).totalDegree≤n*cadFrameDegreeStep n B:=
  cadTangentFrameStage_degree e eqn hB i n j
end
end R604
