module
public import R604.ActualPreparedMixedRootRegular

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem penalizedWallPolynomial_degree {n L:ℕ}(P:MvPolynomial (Fin n) ℝ)(hP:P.totalDegree≤L)(ε:ℝ):
    (penalizedWallPolynomial P L ε).totalDegree≤2*L+2:=by
  unfold penalizedWallPolynomial
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · have H:=(MvPolynomial.totalDegree_pow P 2).trans (Nat.mul_le_mul_left 2 hP)
    omega
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C,zero_add]
    unfold pureEvenPenalty
    apply mvTotalDegree_finset_sum_le
    intro i hi
    apply (MvPolynomial.totalDegree_pow _ _).trans
    rw [MvPolynomial.totalDegree_X,mul_one]

theorem cadMixedCriticalDegree_product_le {n m:ℕ}(e:Fin m↪Fin n)(B D:ℕ):
    (∏j:Fin (n+1),(cadMixedCriticalDegree e B D j+1))≤
      (D+n*cadFrameDegreeStep n B+1)^m*(cadFrameDegreeStep n B+1)^(n+1):=by
  let e':Fin m↪Fin (n+1):=e.trans Fin.castSuccEmb
  let T:Finset (Fin (n+1)):=Finset.univ.map e'
  have hCard:T.card=m:=by simp [T]
  have hMem:∀j:Fin (n+1),j∈T↔j∈Set.range e':=by
    intro j
    simp [T]
  let A:=D+n*cadFrameDegreeStep n B+1
  let C:=cadFrameDegreeStep n B+1
  have he:∀j:Fin (n+1),cadMixedCriticalDegree e B D j+1=if j∈T then A else C:=by
    intro j
    unfold cadMixedCriticalDegree A C
    change (if j∈Set.range e' then _ else _)+1=if j∈T then _ else _
    by_cases h:j∈T
    · rw [if_pos ((hMem j).mp h),if_pos h]
    · have hn:j∉Set.range e':=fun hh=>h ((hMem j).mpr hh)
      rw [if_neg hn,if_neg h]
  change (∏j:Fin (n+1),(cadMixedCriticalDegree e B D j+1))≤A^m*C^(n+1)
  rw [show (∏j:Fin (n+1),(cadMixedCriticalDegree e B D j+1))=(∏j:Fin (n+1), if j∈T then A else C) from Finset.prod_congr rfl (fun j _=>he j)]
  rw [Finset.prod_ite]
  have hFilter:Finset.univ.filter (fun j:Fin (n+1)=>j∈T)=T:=by ext j;simp
  rw [hFilter,Finset.prod_const,Finset.prod_const,hCard]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by unfold C;omega)
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

end
end R604
