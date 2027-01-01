module

public import Gap.Angular.MaskFormSum
public import Gap.Angular.ActualMaskPointwise
public import Mathlib.Topology.Algebra.InfiniteSum.Real

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- An actual graph representative of the second response (Xq). -/
noncomputable def actualAmplitudeSecondResponse (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (z : RoundDomain n) (l : ℤ) : RoundDomain n :=
  let P := graphPhysicalP hn p hρ hs
  (8/amplitudeScale l) • (P z - (2 : ℝ) • P (P z) + P (P (P z)))

theorem actualAmplitudeSecondResponse_value (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) {s : ℝ} (hs : 0 < s) (z : RoundDomain n) (l : ℤ) :
    weightedH2Value p (actualAmplitudeSecondResponse hn p hρ hs z l) =
      weightedH2X p hρ s (actualAmplitudeResponse hn p hρ hs z l) := by
  rw [actualAmplitudeResponse_X]
  simp only [actualAmplitudeSecondResponse, map_smul,map_sub,map_add,weightedGraphPhysicalP_value,
    div_eq_mul_inv]
  module

/-- The six physical terms in the hypothesis of the single-weight proposition. -/
noncomputable def amplitudePredecessorBudget (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (s : ℝ) (y q xq : RoundDomain n) : ℝ :=
  ‖weightedH2Value p q‖^2 + ‖weightedH2Value p xq‖^2 +
    physicalGraphEnergy p h q + physicalGraphEnergy p h xq + physicalGraphEnergy p h y +
    s*‖roundH2Gradient y‖^2

theorem graphClipNorm_controls_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 ≤ s) (y q xq : RoundDomain n) :
    amplitudePredecessorBudget p h s y q xq ≤
      (graphClipNorm p h s y)^2+(graphClipNorm p h s q)^2+(graphClipNorm p h s xq)^2 := by
  have hEq (u : RoundDomain n) : (graphClipNorm p h s u)^2 =
      ‖weightedH2Value p u‖^2+physicalGraphEnergy p h u+s*‖roundH2Gradient u‖^2 := by
    unfold graphClipNorm
    rw [Real.sq_sqrt (graphClipForm_nonneg hn p h hs u),graphClipForm_apply,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    rfl
  simp only [amplitudePredecessorBudget,hEq]
  linarith only [sq_nonneg ‖weightedH2Value p y‖,mul_nonneg hs (sq_nonneg ‖roundH2Gradient q‖),
    mul_nonneg hs (sq_nonneg ‖roundH2Gradient xq‖)]

theorem actual_amplitudePredecessor_scaled_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (z : RoundDomain n) (l : ℤ) :
    let y := actualAmplitudePredecessor hn p h.1.continuous hs z l
    let q := actualAmplitudeResponse hn p h.1.continuous hs z l
    let xq := actualAmplitudeSecondResponse hn p h.1.continuous hs z l
    (amplitudeScale l)^2*amplitudePredecessorBudget p h s y q xq ≤ 1344*(graphClipNorm p h s z)^2 ∧
    (amplitudeScale l)^2*(graphClipNorm p h s q)^2 ≤ 256*(graphClipNorm p h s z)^2 := by
  let P := graphPhysicalP hn p h.1.continuous hs
  let N := graphClipSeminorm hn p h hs.le
  let M := amplitudeScale l
  let y := actualAmplitudePredecessor hn p h.1.continuous hs z l
  let q := actualAmplitudeResponse hn p h.1.continuous hs z l
  let xq := actualAmplitudeSecondResponse hn p h.1.continuous hs z l
  have hM : 0 < M := amplitudeScale_pos l
  have h8 : M*(8/M) = 8 := by field_simp [hM.ne']
  have hy : M • y = (8 : ℝ) • P (P (P z)) := by
    change M • ((8/M) • P (P (P z))) = _
    rw [smul_smul,h8]
  have hq : M • q = (8 : ℝ) • (P (P z)-P (P (P z))) := by
    change M • ((8/M) • (P (P z)-P (P (P z)))) = _
    rw [smul_smul,h8]
  have hxq : M • xq = (8 : ℝ) • (P z-(2 : ℝ) • P (P z)+P (P (P z))) := by
    change M • ((8/M) • (P z-(2 : ℝ) • P (P z)+P (P (P z)))) = _
    rw [smul_smul,h8]
  have hN (u : RoundDomain n) : N (P u) ≤ N u := graphClipNorm_resolvent hn p h hs u
  have h₁ := hN z
  have h₂ := (hN (P z)).trans h₁
  have h₃ := (hN (P (P z))).trans h₂
  have hY : N (M • y) ≤ 8*N z := by
    rw [hy,map_smul_eq_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
    exact mul_le_mul_of_nonneg_left h₃ (by norm_num)
  have hQ : N (M • q) ≤ 16*N z := by
    rw [hq,map_smul_eq_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
    have he := map_sub_le_add N (P (P z)) (P (P (P z)))
    linarith only [h₂,h₃,he]
  have hXQ : N (M • xq) ≤ 32*N z := by
    rw [hxq,map_smul_eq_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
    have hA := map_add_le_add N (P z-(2 : ℝ) • P (P z)) (P (P (P z)))
    have hB := map_sub_le_add N (P z) ((2 : ℝ) • P (P z))
    rw [map_smul_eq_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hB
    linarith only [h₁,h₂,h₃,hA,hB]
  have scaledSq {u : RoundDomain n} {c : ℝ} (hu : N (M • u) ≤ c*N z) :
      M^2*(graphClipNorm p h s u)^2 ≤ c^2*(graphClipNorm p h s z)^2 := by
    have hSq := pow_le_pow_left₀ (apply_nonneg N _) hu 2
    rwa [map_smul_eq_mul,Real.norm_of_nonneg hM.le,mul_pow,mul_pow] at hSq
  have hySq := scaledSq hY
  have hqSq := scaledSq hQ
  have hxqSq := scaledSq hXQ
  have hBudget := mul_le_mul_of_nonneg_left (graphClipNorm_controls_budget hn p h hs.le y q xq) (sq_nonneg M)
  change M^2*amplitudePredecessorBudget p h s y q xq ≤ 1344*(graphClipNorm p h s z)^2 ∧
    M^2*(graphClipNorm p h s q)^2 ≤ 256*(graphClipNorm p h s z)^2
  constructor
  · linarith only [hBudget,hySq,hqSq,hxqSq]
  · norm_num at hqSq
    exact hqSq

/-- A finite coefficient family acts by the actual iterated resolvent.
The bound retains the ℓ¹ norm of the coefficients and no amplitude count. -/
theorem graphClipNorm_resolvent_polynomial (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s)
    (S : Finset ℕ) (c : ℕ → ℝ) (z : RoundDomain n) :
    let P := graphPhysicalP hn p h.1.continuous hs
    graphClipNorm p h s (∑ k ∈ S, c k • (P^[k]) z) ≤ (∑ k ∈ S, |c k|)*graphClipNorm p h s z := by
  let P := graphPhysicalP hn p h.1.continuous hs
  let N := graphClipSeminorm hn p h hs.le
  have hBound (k : ℕ) : N ((P^[k]) z) ≤ N z := by
    induction k with
    | zero => exact le_rfl
    | succ k hk =>
      rw [Function.iterate_succ_apply']
      exact (graphClipNorm_resolvent hn p h hs ((P^[k]) z)).trans hk
  change N (∑ k ∈ S, c k • (P^[k]) z) ≤ (∑ k ∈ S, |c k|)*N z
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i T hi hT =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_mul]
    exact (map_add_le_add N _ _).trans (add_le_add
      (by rw [map_smul_eq_mul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hBound i) (abs_nonneg _))
      hT)

end YauGap.Selection
