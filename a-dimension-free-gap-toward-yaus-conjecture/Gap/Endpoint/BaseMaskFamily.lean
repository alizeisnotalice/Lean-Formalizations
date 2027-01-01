module

public import Gap.Endpoint.MaskBandInterface
public import Gap.Endpoint.PositiveBaseMarker
public import Gap.Angular.MaskPredecessorBudget
public import Gap.Angular.MaskResponseDefect

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Natural retained labels are the corresponding integer labels in the
global dyadic mask family. -/
def retainedMaskLabel : ℕ ↪ ℤ where
  toFun i := (i : ℤ)-1
  inj' := by
    intro i j h
    exact_mod_cast sub_left_inj.mp h

/-- The literal resolved masks, with two adjacent responses and the full
predecessor budget used by the physical two-obstacle construction. -/
def baseMaskGraph {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) {j : ℕ} (hj : 0 < j)
    (i : ℕ) : RoundDomain n :=
  amplitudeMaskGraph dyadicAmplitudeCutoff_smooth (fun _ => dyadicAmplitudeCutoff_zero) hj
    (retainedMaskLabel i) ha

def baseMaskPointwiseBound (j : ℕ) : ℝ :=
  32*((4*(j : ℝ)+1)*(2:ℝ)^(2*(j : ℝ)))

theorem baseMaskPredecessor_nonneg (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 ≤ s) (y q qX : RoundDomain n) :
    let K := amplitudePredecessorBudget p h s y q qX
    0 ≤ K ∧ physicalGraphEnergy p h q ≤ K ∧ physicalGraphEnergy p h qX ≤ K ∧
      ‖weightedH2Value p qX‖^2 ≤ K := by
  have h₁ : 0 ≤ physicalGraphEnergy p h q := by
    have := h.2.2.1.1
    exact (div_nonneg (sq_nonneg _) (by norm_num)).trans (weighted_graph_half hn h p q)
  have h₂ : 0 ≤ physicalGraphEnergy p h qX := by
    have := h.2.2.1.1
    exact (div_nonneg (sq_nonneg _) (by norm_num)).trans (weighted_graph_half hn h p qX)
  have h₃ : 0 ≤ physicalGraphEnergy p h y := by
    have := h.2.2.1.1
    exact (div_nonneg (sq_nonneg _) (by norm_num)).trans (weighted_graph_half hn h p y)
  have hadd := mul_nonneg hs (sq_nonneg ‖roundH2Gradient y‖)
  dsimp only [amplitudePredecessorBudget]
  exact ⟨by positivity,
    by linarith only [sq_nonneg ‖weightedH2Value p q‖,sq_nonneg ‖weightedH2Value p qX‖,h₂,h₃,hadd],
    by linarith only [sq_nonneg ‖weightedH2Value p q‖,sq_nonneg ‖weightedH2Value p qX‖,h₁,h₃,hadd],
    by linarith only [sq_nonneg ‖weightedH2Value p q‖,h₁,h₂,h₃,hadd]⟩

theorem baseMaskPointwiseBound_nonneg (j : ℕ) : 0 ≤ baseMaskPointwiseBound j := by
  unfold baseMaskPointwiseBound
  positivity

theorem baseMask_actual_pointwise (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : 0 < j)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (I : Finset ℕ) :
    let q i := actualAmplitudeResponse hn p h.1.continuous hs (baseMaskGraph ha hj i)
      (retainedMaskLabel i)
    ∀ i ∈ I, ∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s (q i) x| ≤
      baseMaskPointwiseBound j := by
  dsimp only
  let q l := actualAmplitudeResponse hn p h.1.continuous hs
    (amplitudeMaskGraph dyadicAmplitudeCutoff_smooth (fun _ => dyadicAmplitudeCutoff_zero) hj l ha) l
  let J := I.map retainedMaskLabel
  have hSum := actualAmplitudeResponse_pointwise hn p h hs dyadicAmplitudeCutoff_smooth
    (fun _ => dyadicAmplitudeCutoff_zero)
    (fun x => abs_le.mpr ⟨by linarith only [(dyadicAmplitudeCutoff_mem_Icc x).1],
      (dyadicAmplitudeCutoff_mem_Icc x).2⟩) hj ha J
  intro i hi
  have hi' : retainedMaskLabel i ∈ J := Finset.mem_map_of_mem _ hi
  filter_upwards [hSum] with x hx
  exact (Finset.single_le_sum (f := fun l => |weightedH2X p h.1.continuous s (q l) x|)
    (fun l _ => abs_nonneg _) hi').trans hx.2

/-- The finite-list norm estimate has a constant depending only on the
mask order and its one scalar cutoff. -/
theorem baseMask_actual_weighted_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : 0 < j)
    {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (I : Finset ℕ) :
    let y i := actualAmplitudePredecessor hn p h.1.continuous hs (baseMaskGraph ha hj i)
      (retainedMaskLabel i)
    let q i := actualAmplitudeResponse hn p h.1.continuous hs (baseMaskGraph ha hj i)
      (retainedMaskLabel i)
    let qX i := actualAmplitudeSecondResponse hn p h.1.continuous hs (baseMaskGraph ha hj i)
      (retainedMaskLabel i)
    (∑ i ∈ I, (amplitudeLevel i)^2*amplitudePredecessorBudget p h s (y i) (q i) (qX i)) ≤
      (1344 * (2*(4*(j : ℝ)+1+5*(L : ℝ)^2/(j*(Real.log 2)^2)))) *
        (graphClipNorm p h s (smoothGraphMap n ⟨a,ha⟩))^2 := by
  let z l := amplitudeMaskGraph dyadicAmplitudeCutoff_smooth (fun _ => dyadicAmplitudeCutoff_zero) hj l ha
  let y l := actualAmplitudePredecessor hn p h.1.continuous hs (z l) l
  let q l := actualAmplitudeResponse hn p h.1.continuous hs (z l) l
  let qX l := actualAmplitudeSecondResponse hn p h.1.continuous hs (z l) l
  have hF := smooth_dyadic_mask_form_sum hn p h hs.le dyadicAmplitudeCutoff_smooth hL
    (fun _ => dyadicAmplitudeCutoff_zero)
    (fun x => abs_le.mpr ⟨by linarith only [(dyadicAmplitudeCutoff_mem_Icc x).1],
      (dyadicAmplitudeCutoff_mem_Icc x).2⟩) hj (I.map retainedMaskLabel) ha
  change (∑ i ∈ I, (amplitudeLevel i)^2*
      amplitudePredecessorBudget p h s (y (retainedMaskLabel i)) (q (retainedMaskLabel i))
        (qX (retainedMaskLabel i))) ≤ _
  calc
    _ ≤ ∑ i ∈ I, 1344*(graphClipNorm p h s (z (retainedMaskLabel i)))^2 := by
      apply Finset.sum_le_sum
      intro i hi
      change _ ≤ 1344*(graphClipNorm p h s (z (retainedMaskLabel i)))^2
      rw [← amplitudeScale_sub_one_eq_level i]
      exact (actual_amplitudePredecessor_scaled_budget hn p h hs (z (retainedMaskLabel i))
        (retainedMaskLabel i)).1
    _ = 1344*(∑ l ∈ I.map retainedMaskLabel, (graphClipNorm p h s (z l))^2) := by
      rw [Finset.sum_map,Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hF (by norm_num)).trans_eq (mul_assoc _ _ _).symm

end YauGap.Endpoint
