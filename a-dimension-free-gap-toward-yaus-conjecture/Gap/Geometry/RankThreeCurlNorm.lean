module

public import Gap.Geometry.RankThreeCurlHeat
public import Gap.Geometry.RankThreeIsometry

/-! # The exact norm of the actual antisymmetrized covariant derivative -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem roundCurlRankThree_pair (V : Amb n → End n) (x a b c : Amb n) :
    rankThreePair (roundCurlRankThree V x) a b c =
      ⟪b,covDTensor V x a c⟫_ℝ - ⟪a,covDTensor V x b c⟫_ℝ := by
  obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
  unfold roundCurlRankThree
  rw [← hL,map_sub,hL,hL,rankThreeSwap12_pair,covariantRankThree_pair,covariantRankThree_pair]

theorem roundCurlRankThree_tangent (hn : 0 < n) (V : Amb n → End n) :
    TangentRankThree (roundCurlRankThree V) := by
  intro x hx
  rcases covariantRankThree_tangent hn V x hx with ⟨h₁,h₂,h₃⟩
  refine ⟨?_,?_,?_⟩
  · intro b c
    rw [roundCurlRankThree_pair,← covariantRankThree_pair,← covariantRankThree_pair,
      h₁ b c,h₂ b c,sub_zero]
  · intro a c
    rw [roundCurlRankThree_pair,← covariantRankThree_pair,← covariantRankThree_pair,
      h₂ a c,h₁ a c,sub_zero]
  · intro a b
    rw [roundCurlRankThree_pair,← covariantRankThree_pair,← covariantRankThree_pair,
      h₃ a b,h₃ b a,sub_zero]

theorem roundCurlRankThree_normSq (V : Amb n → End n) (x : Amb n) :
    ‖roundCurlRankThree V x‖^2 = 2 * roundTensorHalfCurlSq V x := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [rankThreeSq_eq_basis (roundCurlRankThree V x) e e e]
  simp_rw [roundCurlRankThree_pair]
  let f := fun (i j k : Fin (n+2)) => (⟪e j,covDTensor V x (e i) (e k)⟫_ℝ -
    ⟪e i,covDTensor V x (e j) (e k)⟫_ℝ)^2
  change (∑ i, ∑ j, ∑ k, f i j k) = _
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, f i j k := Finset.sum_comm
    _ = _ := by
      unfold roundTensorHalfCurlSq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change (∑ i, ∑ j, f i j k) = 2 * ((1/2) * ∑ i, ∑ j, columnCurl
        (fun i j k => ⟪e i,covDTensor V x (e j) (e k)⟫_ℝ) i j k ^ 2)
      rw [← mul_assoc,show (2 : ℝ)*(1/2)=1 by norm_num,one_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold f columnCurl
      ring

end YauGap.Geometry
