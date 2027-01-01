module
public import Gap.Recovery.PhysicalCoefficientBudget

@[expose] public noncomputable section
namespace YauGap.Endpoint
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Recovery InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
  {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {s : ℝ} {hs : 0<s} {a : Amb n→ℝ} {ha : ContDiff ℝ ∞ a} {L : NNReal}

namespace CommonOrderObstacleFamily
variable (O : CommonOrderObstacleFamily hn p pair hs ha L)

def clipUp (j i : ℕ) : PhysicalCoefficientInput ρ :=
  PhysicalCoefficientInput.clipped p pair (by exact mul_nonneg (by norm_num) (coefficientOrderParameters L j).θ_pos.le : 0≤2*(coefficientOrderParameters L j).θ) (O.up j i)

def clipUn (j i : ℕ) : PhysicalCoefficientInput ρ :=
  PhysicalCoefficientInput.clipped p pair (by exact mul_nonneg (by norm_num) (coefficientOrderParameters L j).θ_pos.le : 0≤2*(coefficientOrderParameters L j).θ) (O.un j i)

def pairInput (j i : ℕ) : PhysicalCoefficientInput ρ := (O.clipUp j i).add (O.clipUn j i)
def signedInput (j i : ℕ) : PhysicalCoefficientInput ρ := (O.clipUp j i).add (O.clipUn j i).neg
def tailInput (j i : ℕ) : PhysicalCoefficientInput ρ :=
  PhysicalCoefficientInput.sum (Finset.Ico ((j+1)/2) (O.N j)) (fun d=>O.pairInput j (i+d))

def signedDomain (j i : ℕ) : RoundDomain n :=
  (weightedGraphShift hn p pair.1.continuous (mul_pos (half_pos (coefficientOrderParameters L j).ε_pos) hs)).symm (O.signedInput j i).G

def tailDomain (j i : ℕ) : RoundDomain n :=
  (weightedGraphShift hn p pair.1.continuous (mul_pos (half_pos (coefficientOrderParameters L j).ε_pos) hs)).symm (O.tailInput j i).G

theorem signedDomain_value (j i : ℕ) : ⇑(weightedH2Value p (O.signedDomain j i))=O.coefficientValue j i := by
  unfold signedDomain coefficientValue signedInput
  change ⇑(weightedH2Value p ((weightedGraphShift hn p pair.1.continuous
    (mul_pos (half_pos (coefficientOrderParameters L j).ε_pos) hs)).symm
      ((O.clipUp j i).G + -(O.clipUn j i).G))) =
    ⇑(weightedH2Value p ((weightedGraphShift hn p pair.1.continuous
      (mul_pos (half_pos (coefficientOrderParameters L j).ε_pos) hs)).symm
        ((O.clipUp j i).G-(O.clipUn j i).G)))
  rw [sub_eq_add_neg]
theorem tailDomain_value (j i : ℕ) : ⇑(weightedH2Value p (O.tailDomain j i))=O.coefficientTail j i := rfl

theorem pair_nonneg (j i : ℕ) (x : Amb n) : 0≤(O.pairInput j i).g x := by
  change 0≤max (weightedH2Value p (O.up j i) x-2*(coefficientOrderParameters L j).θ) 0+
    max (weightedH2Value p (O.un j i) x-2*(coefficientOrderParameters L j).θ) 0
  exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem signed_abs_le_pair (j i : ℕ) (x : Amb n) :
    |(O.signedInput j i).g x|≤(O.pairInput j i).g x := by
  change |max (weightedH2Value p (O.up j i) x-2*(coefficientOrderParameters L j).θ) 0+
    -max (weightedH2Value p (O.un j i) x-2*(coefficientOrderParameters L j).θ) 0|≤
    max (weightedH2Value p (O.up j i) x-2*(coefficientOrderParameters L j).θ) 0+
    max (weightedH2Value p (O.un j i) x-2*(coefficientOrderParameters L j).θ) 0
  exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)])

theorem pair_pointwise_le {j : ℕ} (hj : 0<j) (hZero : ∀ l≥O.N j,O.up j l=0 ∧ O.un j l=0) (i : ℕ) :
    ∀ᵐ x ∂weighted ρ,(O.pairInput j i).g x≤|weightedH2Value p
      (commonOrderResponse (hn:=hn) (p:=p) (pair:=pair) hs ha j i) x| := by
  let q := commonOrderResponse (hn:=hn) (p:=p) (pair:=pair) hs ha j i
  let P := coefficientOrderParameters L j
  have hC : 0≤2*P.θ := mul_nonneg (by norm_num) P.θ_pos.le
  by_cases hi : i<O.N j
  · have hp := obstacle_solution_below hn p pair hs.le P.ε_pos.le (O.equations j i hi).1
    have hm := obstacle_solution_below hn p pair hs.le P.ε_pos.le (O.equations j i hi).2
    rw [map_neg] at hm
    filter_upwards [hp,hm,Lp.coeFn_neg (weightedH2Value p q)] with x hp hm he
    change weightedH2Value p (O.up j i) x≤weightedH2Value p q x at hp
    change weightedH2Value p (O.un j i) x≤ (-(weightedH2Value p q)) x at hm
    rw [he,Pi.neg_apply] at hm
    change max (weightedH2Value p (O.up j i) x-2*P.θ) 0+
      max (weightedH2Value p (O.un j i) x-2*P.θ) 0≤|weightedH2Value p q x|
    rcases le_total 0 (weightedH2Value p q x) with hx|hx
    · have hneg : weightedH2Value p (O.un j i) x-2*P.θ≤0 := by linarith only [hm,hC,hx]
      rw [max_eq_right hneg,add_zero,abs_of_nonneg hx]
      exact max_le (by linarith only [hp,hC]) hx
    · have hneg : weightedH2Value p (O.up j i) x-2*P.θ≤0 := by linarith only [hp,hC,hx]
      rw [max_eq_right hneg,zero_add,abs_of_nonpos hx]
      exact max_le (by linarith only [hm,hC]) (neg_nonneg.mpr hx)
  · obtain ⟨hu,hv⟩ := hZero i (le_of_not_gt hi)
    have hz : weightedH2Value p (O.up j i)=0 := by rw [hu,map_zero]
    have hz' : weightedH2Value p (O.un j i)=0 := by rw [hv,map_zero]
    have hE (v : RoundDomain n) (hv : weightedH2Value p v=0) : weightedH2Value p v=ᵐ[weighted ρ] (0:Amb n→ℝ) := by
      rw [hv]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [hE _ hz,hE _ hz'] with x hx hx'
    change max (weightedH2Value p (O.up j i) x-2*P.θ) 0+
      max (weightedH2Value p (O.un j i) x-2*P.θ) 0≤|weightedH2Value p q x|
    rw [show weightedH2Value p (O.up j i) x=0 from hx,show weightedH2Value p (O.un j i) x=0 from hx',zero_sub,
      max_eq_right (neg_nonpos.mpr hC),add_zero]
    exact abs_nonneg _

theorem pair_pointwise_sum {j : ℕ} (hj : 0<j) (hZero : ∀ l≥O.N j,O.up j l=0 ∧ O.un j l=0) (V : Finset ℕ) :
    ∀ᵐ x ∂weighted ρ, (∑ i∈V,(O.pairInput j i).g x)≤baseMaskPointwiseBound j := by
  have h := actual_base_response_sum_abs hn p pair hs hj ha V
  filter_upwards [h,(ae_ball_iff V.finite_toSet.countable).mpr (fun i _=>O.pair_pointwise_le hj hZero i)] with x hx hJ
  refine (Finset.sum_le_sum hJ).trans ?_
  simpa only [commonOrderResponse,dite_eq_left hj] using hx

theorem signed_bound {j : ℕ} (hj : 0<j) (hZero : ∀ l≥O.N j,O.up j l=0 ∧ O.un j l=0) (i : ℕ) :
    ∀ᵐ x ∂round n, |(O.signedInput j i).g x|≤baseMaskPointwiseBound j := by
  apply (Measure.absolutelyContinuous_of_le_smul p.le_weighted)
  filter_upwards [O.pair_pointwise_sum hj hZero {i}] with x hx
  exact (O.signed_abs_le_pair j i x).trans (by simpa only [Finset.sum_singleton] using hx)

theorem tail_bound {j : ℕ} (hj : 0<j) (hZero : ∀ l≥O.N j,O.up j l=0 ∧ O.un j l=0) (i : ℕ) :
    ∀ᵐ x ∂round n, |(O.tailInput j i).g x|≤baseMaskPointwiseBound j := by
  let D := Finset.Ico ((j+1)/2) (O.N j)
  let e : ℕ ↪ ℕ := ⟨fun d=>i+d,fun _ _ h=>Nat.add_left_cancel h⟩
  apply (Measure.absolutelyContinuous_of_le_smul p.le_weighted)
  filter_upwards [O.pair_pointwise_sum hj hZero (D.map e)] with x hx
  rw [Finset.sum_map] at hx
  change |(∑ d∈D,(O.pairInput j (i+d)).g) x|≤_
  rw [Finset.sum_apply,abs_of_nonneg (Finset.sum_nonneg fun d _=>O.pair_nonneg j (i+d) x)]
  exact hx

theorem pair_norm_le (j i : ℕ) :
    (O.pairInput j i).norm pair hs.le≤graphClipNorm p pair s (O.up j i)+graphClipNorm p pair s (O.un j i) :=
  (PhysicalCoefficientInput.norm_add_le pair hs.le _ _).trans
    (add_le_add (PhysicalCoefficientInput.clipped_norm_le hn p pair hs.le _ _)
      (PhysicalCoefficientInput.clipped_norm_le hn p pair hs.le _ _))

theorem signed_norm_le (j i : ℕ) :
    (O.signedInput j i).norm pair hs.le≤graphClipNorm p pair s (O.up j i)+graphClipNorm p pair s (O.un j i) := by
  apply (PhysicalCoefficientInput.norm_add_le pair hs.le _ _).trans
  rw [PhysicalCoefficientInput.norm_neg]
  exact add_le_add (PhysicalCoefficientInput.clipped_norm_le hn p pair hs.le _ _)
    (PhysicalCoefficientInput.clipped_norm_le hn p pair hs.le _ _)

theorem signed_norm_budget {j : ℕ} (hj : 0<j)
    (hZero : ∀ l≥O.N j,O.up j l=0 ∧ O.un j l=0)
    (hNorm : (graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2≤4)
    (hL : LipschitzWith L dyadicAmplitudeCutoff) (I : Finset ℕ) :
    ∑ i∈I,(amplitudeLevel i)^2*((O.signedInput j i).norm pair hs.le)^2≤200*commonOrderCostBound L j := by
  refine (Finset.sum_le_sum (fun i _=>?_)).trans (physical_coefficient_pair_budget O hj hZero hNorm hL I)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (amplitudeLevel_pos i).le (apply_nonneg _ _))
    (mul_le_mul_of_nonneg_left (O.signed_norm_le j i) (amplitudeLevel_pos i).le) 2

theorem tail_norm_budget {j : ℕ} (hj : 0<j)
    (hZero : ∀ l≥O.N j,O.up j l=0 ∧ O.un j l=0)
    (hNorm : (graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2≤4)
    (hL : LipschitzWith L dyadicAmplitudeCutoff) (I : Finset ℕ) :
    ∑ i∈I,(amplitudeLevel i)^2*((O.tailInput j i).norm pair hs.le)^2≤800*commonOrderCostBound L j := by
  let D := Finset.Ico ((j+1)/2) (O.N j)
  let F l := amplitudeLevel l*(graphClipNorm p pair s (O.up j l)+graphClipNorm p pair s (O.un j l))
  have hB : 0≤200*commonOrderCostBound L j := mul_nonneg (by norm_num) (commonOrderCostBound_pos L j).le
  have hTail (i : ℕ) : (O.tailInput j i).norm pair hs.le ≤
      ∑ d∈D,(graphClipNorm p pair s (O.up j (i+d))+graphClipNorm p pair s (O.un j (i+d))) :=
    (PhysicalCoefficientInput.norm_sum_le pair hs.le D _).trans (Finset.sum_le_sum fun d _=>O.pair_norm_le j (i+d))
  calc
    _ ≤ ∑ i∈I,(∑ d∈D,(1/2:ℝ)^d*F (i+d))^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      apply pow_le_pow_left₀ (mul_nonneg (amplitudeLevel_pos i).le (apply_nonneg _ _)) _ 2
      calc
        _ ≤ amplitudeLevel i*(∑ d∈D,(graphClipNorm p pair s (O.up j (i+d))+graphClipNorm p pair s (O.un j (i+d)))) :=
          mul_le_mul_of_nonneg_left (hTail i) (amplitudeLevel_pos i).le
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          unfold F
          rw [← mul_assoc,← amplitudeLevel_add_shift]
    _ ≤ (2*(1/2:ℝ)^0)^2*(200*commonOrderCostBound L j) :=
      finite_dyadic_tail_square_le I D 0 (fun d _=>Nat.zero_le d) F hB (physical_coefficient_pair_budget O hj hZero hNorm hL)
    _ = _ := by ring

end CommonOrderObstacleFamily
end YauGap.Endpoint
