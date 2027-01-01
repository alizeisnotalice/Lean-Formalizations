module

public import Gap.Angular.LocalCasimirPolar
public import Gap.Geometry.RankThreeCurlHeat
public import Gap.Geometry.RankThreeCurlNorm

open InnerProductSpace
open scoped InnerProductSpace ContDiff

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem halfCurlPair_rankThree (V W : Amb n → End n) (x : Amb n) :
    halfCurlPair V W x = (1/2 : ℝ)*⟪roundCurlRankThree V x, roundCurlRankThree W x⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hInner (S T : RankThree n) : ⟪S,T⟫_ℝ =
      ∑ i, ∑ j, ∑ k, rankThreePair S (e i) (e j) (e k)*rankThreePair T (e i) (e j) (e k) := by
    rw [PiLp.inner_apply,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [rankThreePair_e,rankThreePair_e]
    simp only [RCLike.inner_apply,RCLike.conj_to_real]
    exact mul_comm _ _
  rw [hInner]
  have hCurl (T : Amb n → End n) (a b c : Amb n) :
      rankThreePair (roundCurlRankThree T x) a b c = roundTensorCurl T x a b c :=
    roundCurlRankThree_pair T x a b c
  simp only [hCurl,halfCurlPair,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem halfCurlPair_heat (hn : 0 < n) (t : NNReal) {V W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    halfCurlPair V (tensorRotationHeat hn t W) x =
      (1/2 : ℝ)*⟪roundCurlRankThree V x,
        rankThreeRotationHeat hn t (roundCurlRankThree W) x⟫_ℝ := by
  rw [halfCurlPair_rankThree,roundCurlRankThree_rotationHeat hn t hW x]

end YauGap.Geometry
