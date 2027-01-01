module

public import Gap.Angular.MaskCutoff
public import Gap.Angular.SelectedMaskLimit
public import Gap.Angular.MaskPredecessorBudget

open MeasureTheory Filter
open scoped ContDiff Topology

@[expose] public section

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem dyadic_masks_weighted_budgets (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s)
    {χ : ℝ → ℝ} {L : NNReal} (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ)
    (hsupp : ∀ u, 2 < |u| → χ u = 0) (hc : ∀ u, |χ u| ≤ 1)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) :
    let z l := amplitudeMaskGraph hχ hsupp hj l ha
    let y l := actualAmplitudePredecessor hn p h.1.continuous hs (z l) l
    let q l := actualAmplitudeResponse hn p h.1.continuous hs (z l) l
    let xq l := actualAmplitudeSecondResponse hn p h.1.continuous hs (z l) l
    let C := 2*(5+5*(L : ℝ)^2/(Real.log 2)^2)*(j : ℝ)*
      (graphClipNorm p h s (smoothGraphMap n ⟨a,ha⟩))^2
    (∑ l ∈ S, (amplitudeScale l)^2*amplitudePredecessorBudget p h s (y l) (q l) (xq l)) ≤ 1344*C ∧
      (∑ l ∈ S, (amplitudeScale l)^2*(graphClipNorm p h s (q l))^2) ≤ 256*C := by
  let z l := amplitudeMaskGraph hχ hsupp hj l ha
  let y l := actualAmplitudePredecessor hn p h.1.continuous hs (z l) l
  let q l := actualAmplitudeResponse hn p h.1.continuous hs (z l) l
  let xq l := actualAmplitudeSecondResponse hn p h.1.continuous hs (z l) l
  let C := 2*(5+5*(L : ℝ)^2/(Real.log 2)^2)*(j : ℝ)*
    (graphClipNorm p h s (smoothGraphMap n ⟨a,ha⟩))^2
  have hJ : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  let L₀ := 5*(L : ℝ)^2/(Real.log 2)^2
  have hL₀ : 0 ≤ L₀ := by unfold L₀; positivity
  have hD : 5*(L : ℝ)^2/(j*(Real.log 2)^2) ≤ L₀ * j := by
    rw [mul_comm (j : ℝ),← div_div]
    change L₀/(j : ℝ) ≤ L₀*(j : ℝ)
    exact (div_le_self hL₀ hJ).trans (le_mul_of_one_le_right hL₀ hJ)
  have hN : (∑ l ∈ S, (graphClipNorm p h s (z l))^2) ≤ C := by
    refine (smooth_dyadic_mask_form_sum hn p h hs.le hχ hL hsupp hc hj S ha).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [hD,hJ]
  have hB (l : ℤ) := actual_amplitudePredecessor_scaled_budget hn p h hs (z l) l
  change (∑ l ∈ S, (amplitudeScale l)^2*amplitudePredecessorBudget p h s (y l) (q l) (xq l)) ≤ 1344*C ∧
    (∑ l ∈ S, (amplitudeScale l)^2*(graphClipNorm p h s (q l))^2) ≤ 256*C
  constructor
  · refine (Finset.sum_le_sum fun l (_ : l ∈ S) ↦ (hB l).1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hN (by norm_num)
  · refine (Finset.sum_le_sum fun l (_ : l ∈ S) ↦ (hB l).2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hN (by norm_num)

theorem dyadic_masks_pointwise_exhaustion (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : ∀ u, 2 < |u| → χ u = 0) (hc : ∀ u, |χ u| ≤ 1)
    {j : ℕ} (hj : 0 < j) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) :
    let z l := amplitudeMaskGraph hχ hsupp hj l ha
    let q l := actualAmplitudeResponse hn p h.1.continuous hs (z l) l
    let V := weightedH2Value p
    let X := weightedH2X p h.1.continuous s
    let C := (4*(j : ℝ)+1) * (2 : ℝ)^(2*(j : ℝ))
    ∀ᵐ x ∂weighted ρ, Summable (fun l ↦ |V (q l) x|) ∧ Summable (fun l ↦ |X (q l) x|) ∧
      (∑' l, |V (q l) x|) ≤ 16*C ∧ (∑' l, |X (q l) x|) ≤ 32*C := by
  let z l := amplitudeMaskGraph hχ hsupp hj l ha
  let q l := actualAmplitudeResponse hn p h.1.continuous hs (z l) l
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  let C := (4*(j : ℝ)+1) * (2 : ℝ)^(2*(j : ℝ))
  have hAE : ∀ᵐ x ∂weighted ρ, ∀ S : Finset ℤ, (∑ l ∈ S, |V (q l) x|) ≤ 16*C ∧
      (∑ l ∈ S, |X (q l) x|) ≤ 32*C :=
    ae_all_iff.mpr (fun S ↦ actualAmplitudeResponse_pointwise hn p h hs hχ hsupp hc hj ha S)
  filter_upwards [hAE] with x hx
  exact ⟨summable_of_sum_le (fun _ ↦ abs_nonneg _) (fun S ↦ (hx S).1),
    summable_of_sum_le (fun _ ↦ abs_nonneg _) (fun S ↦ (hx S).2),
    Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) (fun S ↦ (hx S).1),
    Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) (fun S ↦ (hx S).2)⟩

end YauGap.Selection
