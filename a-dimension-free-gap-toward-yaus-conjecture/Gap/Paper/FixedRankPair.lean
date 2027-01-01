module
public import Gap.Paper.FixedRankRotation
public import Gap.Geometry.TensorHeatBasis

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Classical
set_option maxHeartbeats 1500000
variable {n k:ℕ}

def fixedRankPair (T:FixedRank n k)(v:Fin k→Amb n):ℝ:=
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ∑ a,T.ofLp a*∏j,⟪e (a j),v j⟫_ℝ

theorem fixedRankPair_basis (T:FixedRank n k)(a:Fin k→Fin (n+2)):
    let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
    fixedRankPair T (fun j=>e (a j))=T.ofLp a:=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have he (i j:Fin (n+2)):⟪e i,e j⟫_ℝ=if i=j then 1 else 0:=orthonormal_iff_ite.mp e.orthonormal i j
  have hp (b:Fin k→Fin (n+2)):(∏ j,⟪e (b j),e (a j)⟫_ℝ)=(if b=a then 1 else 0):=by
    by_cases h:b=a
    · simp [h,he]
    · have h₁:∃ j,b j≠a j:=by
        by_contra H
        push Not at H
        exact h (funext H)
      obtain ⟨j,hj⟩:=h₁
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [he,hj])
  change (∑b,T.ofLp b*∏j,⟪e (b j),e (a j)⟫_ℝ)=T.ofLp a
  simp only [hp,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem fixedRank_ext {T U:FixedRank n k}(h:∀v,fixedRankPair T v=fixedRankPair U v):T=U:=by
  ext a
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  exact (fixedRankPair_basis T a).symm.trans ((h (fun j=>e (a j))).trans (fixedRankPair_basis U a))

private theorem fixedRank_finite_expansion {ι J:Type*}[Fintype ι][Fintype J][DecidableEq J]
    (m:ι→ι→ℝ)(T:(J→ι)→ℝ)(v:J→ι→ℝ):
    (∑a:J→ι,(∑b,T b*∏j,m (b j) (a j))*(∏j,v j (a j)))=
      ∑b,T b*∏j,∑i,m (b j) i*v j i:=by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [mul_assoc]
  rw [←Finset.mul_sum]
  congr 1
  simp_rw [←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j u=>m (b j) u*v j u)).symm

theorem fixedRankAmbientMatrix_vector (A:End n)(i:Fin (n+2))(u:Amb n):
    let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
    (∑j,fixedRankAmbientMatrix A i j*⟪e j,u⟫_ℝ)=⟪e i,A u⟫_ℝ:=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  change (∑j,fixedRankAmbientMatrix A i j*⟪e j,u⟫_ℝ)=⟪e i,A u⟫_ℝ
  have he(j:Fin (n+2)):fixedRankAmbientMatrix A i j=⟪e i,A (e j)⟫_ℝ:=fixedRankAmbientMatrix_apply A i j
  simp_rw [he]
  calc
    _ = ⟪e i,A (∑j,⟪e j,u⟫_ℝ•e j)⟫_ℝ :=by
      rw [map_sum,inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,real_inner_smul_right,mul_comm]
    _ = _ := by rw [e.sum_repr']

theorem fixedRankPair_pullback (A:End n)(T:FixedRank n k)(v:Fin k→Amb n):
    fixedRankPair (fixedRankPullback A T) v=fixedRankPair T (fun j=>A (v j)):=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let m:=fixedRankAmbientMatrix A
  let ξ (j:Fin k)(i:Fin (n+2)):=⟪e i,v j⟫_ℝ
  let F:(Fin k→Fin (n+2))→ℝ:=fun a=>T.ofLp a
  change (∑a,(fixedRankPullback A T).ofLp a*∏j,ξ j (a j))=
    ∑b,F b*∏j,⟪e (b j),A (v j)⟫_ℝ
  calc
    _ = ∑a:Fin k→Fin (n+2),(∑b,F b*∏j,m (b j) (a j))*(∏j,ξ j (a j)) :=by
      apply Finset.sum_congr rfl
      intro a _
      exact congrArg (fun z:ℝ=>z*(∏j,ξ j (a j))) (fixedRankPullback_apply A T a)
    _ = ∑b,F b*∏j,∑i,m (b j) i*ξ j i :=fixedRank_finite_expansion m F ξ
    _ = _ :=by
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      exact fixedRankAmbientMatrix_vector A (b j) (v j)

end YauGap.Geometry
