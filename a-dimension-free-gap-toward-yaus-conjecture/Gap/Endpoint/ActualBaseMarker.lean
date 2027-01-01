module

public import Gap.Endpoint.BaseMaskFamily

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Retention of the positive marker constructed from the actual positive
and negative round obstacles and the resolvent on the global weighted law. -/
def HasBaseMarker (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (θ K₀ : ℝ) (I : Finset ℕ)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (M : Amb n → ℝ) {j : ℕ} (hj : 0 < j) : Prop :=
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  ∃ up un : ℕ → RoundDomain n,
    let q i := actualAmplitudeResponse hn p h.1.continuous hs (baseMaskGraph ha hj i)
      (retainedMaskLabel i)
    let Z := obstacleZ p h s ε
    let V := weightedH2Value p
    let F i := positiveObstacleMarker hn p h hs hε θ (up i)
    let Y i := {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i) ∧
      1/2 ≤ F i x ∧ 1/2 ≤ V (up i) x ∧ M x ≤ K₀*amplitudeLevel i}
    (∀ i ∈ I, MeasurableSet (Y i)) ∧
    (∀ i ∈ I, (∀ᵐ x ∂weighted ρ, max
      (obstacleY p h ε (up i) x-V (intrinsicHeatAverageGraph hn p h (ε^2) (q i)) x)
      (Z (up i) x-Z (q i) x) = 0) ∧ (∀ᵐ x ∂weighted ρ, max
      (obstacleY p h ε (un i) x-V (intrinsicHeatAverageGraph hn p h (ε^2) (-q i)) x)
      (Z (un i) x-Z (-q i) x) = 0)) ∧
    (1/32 : ℝ≥0∞) ≤ ∑ i ∈ I, ENNReal.ofReal (amplitudeLevel i)^2*(weighted ρ) (Y i)

theorem actual_base_marker (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    [IsProbabilityMeasure (weighted ρ)] {s : ℝ} (hs : 0 < s) {ε θ K₀ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hθ : 0 ≤ θ) (hK₀ : 0 < K₀)
    {j : ℕ} (hj : 0 < j) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a)
    (I : Finset ℕ) (M : Lp ℝ 2 (weighted ρ)) {U : ℝ}
    (hδ : 2*θ+(ε/2)*baseMaskPointwiseBound j ≤ 1/16)
    (hSmall : 6528*Real.sqrt ε*U ≤ 1/64)
    (hBand : (1/16 : ℝ≥0∞) ≤ ∑ i ∈ I, ENNReal.ofReal (amplitudeLevel i)^2 *
      (weighted ρ) {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)})
    (hBudget :
      let y i := actualAmplitudePredecessor hn p h.1.continuous hs (baseMaskGraph ha hj i)
        (retainedMaskLabel i)
      let q i := actualAmplitudeResponse hn p h.1.continuous hs (baseMaskGraph ha hj i)
        (retainedMaskLabel i)
      let qX i := actualAmplitudeSecondResponse hn p h.1.continuous hs (baseMaskGraph ha hj i)
        (retainedMaskLabel i)
      (∑ i ∈ I, (amplitudeLevel i)^2*amplitudePredecessorBudget p h s (y i) (q i) (qX i)) ≤ U)
    (hLoss :
      let z := baseMaskGraph ha hj
      let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
      384*((∑ i ∈ I, ‖weightedH2Value p (amplitudeLevel i • q i-z i)‖^2) +
        (∑ i ∈ I, (amplitudeLevel i)^2 * graphDefectPair p h.2.1.continuous (q i) (q i))) +
        K₀⁻¹^2*‖M‖^2 ≤ 1/64) :
    HasBaseMarker hn p h hs hε θ K₀ I ha M hj := by
  let z := baseMaskGraph ha hj
  let y i := actualAmplitudePredecessor hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let qX i := actualAmplitudeSecondResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let K i := amplitudePredecessorBudget p h s (y i) (q i) (qX i)
  let E i := ‖weightedH2Value p (amplitudeLevel i • q i-z i)‖^2
  let J i := (amplitudeLevel i)^2 * graphDefectPair p h.2.1.continuous (q i) (q i)
  have hK (i : ℕ) := baseMaskPredecessor_nonneg hn p h hs.le (y i) (q i) (qX i)
  have hqX (i : ℕ) := actualAmplitudeSecondResponse_value hn p h.1.continuous hs
    (z i) (retainedMaskLabel i)
  have hMass := baseMask_actual_pointwise hn p h hs hj ha I
  have hSmall' := (mul_le_mul_of_nonneg_left hBudget
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 6528) (Real.sqrt_nonneg ε))).trans hSmall
  have hErr : (192:ℝ≥0∞)*(∑ i ∈ I, ENNReal.ofReal (E i))+
      384*ENNReal.ofReal (∑ i ∈ I, J i)+
      ENNReal.ofReal (K₀⁻¹)^2*(∫⁻ x, ENNReal.ofReal (M x^2) ∂weighted ρ) ≤ 1/64 := by
    have hJ (i : ℕ) : 0 ≤ J i :=
      mul_nonneg (sq_nonneg _) (graphDefectPair_nonneg hn p h (q i))
    have hE (i : ℕ) : 0 ≤ E i := sq_nonneg _
    have hh := ENNReal.ofReal_le_ofReal hLoss
    change ENNReal.ofReal (384*((∑ i ∈ I, E i)+(∑ i ∈ I, J i))+K₀⁻¹^2*‖M‖^2) ≤ _ at hh
    have hNonneg : 0 ≤ (∑ i ∈ I, E i)+(∑ i ∈ I, J i) := add_nonneg (Finset.sum_nonneg (fun i _ => hE i)) (Finset.sum_nonneg (fun i _ => hJ i))
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num : (0:ℝ) ≤ 384) hNonneg) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 384),
      ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => hE i)) (Finset.sum_nonneg (fun i _ => hJ i)),
      ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (inv_nonneg.mpr hK₀.le),
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 64)] at hh
    norm_num only [ENNReal.ofReal_ofNat,ENNReal.ofReal_one] at hh
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hE i),weighted_L2_square_lintegral]
    apply le_trans _ hh
    rw [mul_add]
    exact add_le_add (add_le_add (mul_le_mul' (by norm_num : (192:ℝ≥0∞) ≤ 384) le_rfl) le_rfl) le_rfl
  exact exists_positive_base_marker hn p h hs hK₀ hε hε₁ hθ hδ
    I a M ha.continuous.measurable (Lp.stronglyMeasurable M).measurable z q qX K
    (fun i _ => (hK i).1) hSmall' (fun i _ => hqX i) (fun i _ => (hK i).2.1)
    (fun i _ => (hK i).2.2.1) (fun i _ => by rw [← hqX i]; exact (hK i).2.2.2)
    hMass hBand (fun i _ => physical_mask_eq_amplitude_on_band p ha i hj) hErr

end YauGap.Endpoint
