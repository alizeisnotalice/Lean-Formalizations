module

public import Gap.Geometry.RankThreeTimeDual
public import Gap.Selection.PotentialPairing

/-! # The genuine rank-three volume Dirichlet form as a bilinear bound -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Selection
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 500000 in
theorem round_rankThree_casimir_pair_abs (hn : 0 < n) {V W : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    |roundRankThreePair n (rankThreeCasimir V) W| ≤
      Real.sqrt (∫ x, rankThreeLieEnergy V x ∂round n) *
        Real.sqrt (∫ x, rankThreeLieEnergy W x ∂round n) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let P := Fin (n+2) × Fin (n+2)
  let K (p : P) := planeKilling (e p.1) (e p.2)
  let D (R : Amb n → RankThree n) (p : P) := rankThreeLieDerivative (K p) R
  let f (R : Amb n → RankThree n) (p : P) := ∫ x, ‖D R p x‖^2 ∂round n
  let c := 1/(2*(n : ℝ))
  have hc : 0 ≤ c := by unfold c; positivity
  have hf (R : Amb n → RankThree n) (p : P) : 0 ≤ f R p := integral_nonneg fun _ => sq_nonneg _
  have hPair (p : P) : |roundRankThreePair n (D V p) (D W p)| ≤
      Real.sqrt (f V p)*Real.sqrt (f W p) :=
    integral_inner_abs_le_norm_factors
      (round_integrable_of_continuous ((rankThreeLieDerivative_contDiff (K p) hV).continuous.norm.pow 2))
      (round_integrable_of_continuous ((rankThreeLieDerivative_contDiff (K p) hW).continuous.norm.pow 2))
  have hSum (R : Amb n → RankThree n) (hR : ContDiff ℝ ∞ R) :
      ∫ x, rankThreeLieEnergy R x ∂round n = c*∑ p, f R p := by
    unfold rankThreeLieEnergy
    dsimp only
    rw [integral_const_mul,Fintype.sum_prod_type]
    have hi (i j : Fin (n+2)) : Integrable (fun x => ‖D R (i,j) x‖^2) (round n) :=
      round_integrable_of_continuous ((rankThreeLieDerivative_contDiff (K (i,j)) hR).continuous.norm.pow 2)
    change (c*∫ x, ∑ i, ∑ j, ‖D R (i,j) x‖^2 ∂round n) = c*∑ i, ∑ j, f R (i,j)
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    simp_rw [integral_finsetSum Finset.univ (fun j _ => hi _ j)]
    rfl
  rw [round_rankThree_casimir_pair hn hV hW,abs_neg,hSum V hV,hSum W hW]
  change |c*∑ i, ∑ j, roundRankThreePair n (D V (i,j)) (D W (i,j))| ≤ _
  have hp := Fintype.sum_prod_type (fun p : P => roundRankThreePair n (D V p) (D W p))
  rw [← hp,abs_mul,abs_of_nonneg hc,Real.sqrt_mul hc,Real.sqrt_mul hc]
  have hA : |∑ p, roundRankThreePair n (D V p) (D W p)| ≤
      ∑ p, Real.sqrt (f V p)*Real.sqrt (f W p) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hPair p)
  have hB := Real.sum_sqrt_mul_sqrt_le Finset.univ (hf V) (hf W)
  refine (mul_le_mul_of_nonneg_left (hA.trans hB) hc).trans_eq ?_
  rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt hc]

end YauGap.Geometry
