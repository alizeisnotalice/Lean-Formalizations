module

public import Gap.Angular.SampledCurlSource
public import Gap.Geometry.RankThreeIsometry
public import Gap.Geometry.TensorHeatHilbertSchmidt

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

variable {n : ℕ}

/-- The antisymmetric product occurring in (W14), represented in the
genuine Hilbert space of rank-three covariant tensors. -/
def wedgeRankThree (d : Amb n) (T : End n) : RankThree n :=
  rankThreeOfForm (wedgeTensor d T)

theorem wedgeRankThree_normSq (d : Amb n) (T : End n) :
    ‖wedgeRankThree d T‖^2 ≤ 4*‖d‖^2*hsSq T := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let a i := ⟪d,e i⟫_ℝ
  let b j k := ⟪e j,T (e k)⟫_ℝ
  have hW (i j k : Fin (n+2)) :
      rankThreePair (wedgeRankThree d T) (e i) (e j) (e k) = a i*b j k-a j*b i k := by
    rw [rankThreePair_e]
    rfl
  have hT : (∑ j, ∑ k, (b j k)^2) = hsSq T := by
    unfold hsSq
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  have hD : (∑ i, (a i)^2) = ‖d‖^2 := by
    simpa only [a,real_inner_comm d,Real.norm_eq_abs,sq_abs] using e.sum_sq_norm_inner_right d
  let P i j k := (a i*b j k)^2
  have hP : (∑ i, ∑ j, ∑ k, P i j k) = ‖d‖^2*hsSq T := by
    simp only [P,mul_pow,← Finset.mul_sum,hT,← Finset.sum_mul,hD]
  have hP' : (∑ i, ∑ j, ∑ k, P j i k) = ‖d‖^2*hsSq T :=
    Finset.sum_comm.trans hP
  rw [rankThreeSq_eq_basis _ e e e]
  simp only [hW]
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, 2*(P i j k+P j i k) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      change (a i*b j k-a j*b i k)^2 ≤ 2*((a i*b j k)^2+(a j*b i k)^2)
      nlinarith only [sq_nonneg (a i*b j k+a j*b i k)]
    _ = _ := by simp only [← Finset.mul_sum,Finset.sum_add_distrib,hP,hP']; ring

theorem wedgeRankThree_norm_le (d : Amb n) (T : End n) :
    ‖wedgeRankThree d T‖ ≤ 2*‖d‖*Real.sqrt (hsSq T) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*‖d‖*Real.sqrt (hsSq T))).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (show 0 ≤ hsSq T from sq_nonneg _)]
  simpa only [show (2:ℝ)^2=4 by norm_num] using wedgeRankThree_normSq d T

theorem hsSq_rankOne_unit (ν : Amb n) (hν : ‖ν‖ = 1) : hsSq (rankOne ℝ ν ν) = 1 := by
  rw [hsSq_eq_sum_columns]
  simp only [rankOne_apply,norm_smul,Real.norm_eq_abs,hν,mul_one,sq_abs]
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have h := e.sum_sq_norm_inner_right ν
  simpa only [real_inner_comm ν,Real.norm_eq_abs,sq_abs,hν,one_pow] using h

end YauGap.Geometry
