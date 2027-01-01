module

public import Gap.Angular.MaskGapSum

open MeasureTheory Filter
open scoped ContDiff ENNReal

@[expose] public section

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem smooth_graph_defect_uncentered (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    letI : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
    let z := smoothRoundH2 (round n) (round_support n) f hf
    physicalGraphDefect p h z z = defectFormValue (weighted ρ) A f := by
  let _ := h.2.2.1.1
  let z := smoothRoundH2 (round n) (round_support n) f hf
  change physicalGraphDefect p h z z = _
  have hE : physicalGraphEnergy p h z = energy (weighted ρ) A f := smooth_graph_energy hn p h ⟨f,hf⟩
  rw [physicalGraphDefect_eq_centered,hE,weighted_graph_centered_smooth_norm_sq p hf]
  unfold defectFormValue
  ring

/-- Both response budgets of (5.3). The right sides are explicit in the
cutoff, the selected test's mass/energy and the adjacent response error. -/
theorem smooth_dyadic_mask_response_budgets (hn : 2 ≤ n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ)
    (hsupp : ∀ u, 2 < |u| → χ u = 0) (hc : ∀ u, |χ u| ≤ 1)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ) {a b : Amb n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hX : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x)
    (hm : (∫ x, a x ∂weighted ρ) = 0) :
    letI : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
    let τ := weighted ρ
    let npos : 0 < n := by omega
    let z l := amplitudeMaskGraph hχ hsupp hj l ha
    let q l := actualAmplitudeResponse npos p h.1.continuous hs (z l) l
    let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
    let DM := (2*(4*(j : ℝ)+1)+3*D)*Real.sqrt (defectFormValue τ A a)*Real.sqrt (energy τ A a) +
      D*(energy τ A a+(1+massSq τ a)^2)
    let DG := 3*((4*(j : ℝ)+1)*Real.sqrt (massSq τ a)*Real.sqrt (massSq τ (b-a))) +
      D*(s*roundGradSq n a + 64*massSq τ a)
    (∑ l ∈ S, (graphClipNorm p h s (amplitudeScale l • q l-z l))^2) ≤ 74*DG+441*DM ∧
    (∑ l ∈ S, (amplitudeScale l)^2*physicalGraphDefect p h (q l) (q l)) ≤ 64*DM := by
  let _ := h.2.2.1.1
  let npos : 0 < n := by omega
  let τ := weighted ρ
  let z l := amplitudeMaskGraph hχ hsupp hj l ha
  let q l := actualAmplitudeResponse npos p h.1.continuous hs (z l) l
  let φ l := amplitudeMask χ j l ∘ a
  let P := graphPhysicalP npos p h.1.continuous hs
  let w l := (2 : ℝ) • P (z l) - z l
  let V := weightedH2Value p
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
  let DM := (2*(4*(j : ℝ)+1)+3*D)*Real.sqrt (defectFormValue τ A a)*Real.sqrt (energy τ A a) +
    D*(energy τ A a+(1+massSq τ a)^2)
  let DG := 3*((4*(j : ℝ)+1)*Real.sqrt (massSq τ a)*Real.sqrt (massSq τ (b-a))) +
    D*(s*roundGradSq n a+64*massSq τ a)
  have hDef (l : ℤ) : physicalGraphDefect p h (z l) (z l) = defectFormValue τ A (φ l) :=
    smooth_graph_defect_uncentered npos p h ((amplitudeMask_smooth hχ hsupp hj l).comp ha)
  have hD : (∑ l ∈ S, physicalGraphDefect p h (z l) (z l)) ≤ DM := by
    simp only [hDef]
    exact smooth_dyadic_defect_sum_le hn h hχ hL hsupp hc hj S ha hm
  have hG : (∑ l ∈ S, (‖V (w l)‖^2+s*‖G (w l)‖^2)) ≤ DG :=
    smooth_dyadic_resolvent_gap_sum npos p h hs hχ hL hsupp hc hj S ha hb hX
  change (∑ l ∈ S, (graphClipNorm p h s (amplitudeScale l • q l-z l))^2) ≤ 74*DG+441*DM ∧
    (∑ l ∈ S, (amplitudeScale l)^2*physicalGraphDefect p h (q l) (q l)) ≤ 64*DM
  constructor
  · calc
      _ ≤ ∑ l ∈ S, (74*(‖V (w l)‖^2+s*‖G (w l)‖^2) + 441*physicalGraphDefect p h (z l) (z l)) :=
        Finset.sum_le_sum fun l _ ↦ actual_maskResponse_graph_error_sq npos p h hs (z l) l
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hG (by norm_num))
          (mul_le_mul_of_nonneg_left hD (by norm_num))
  · calc
      _ ≤ ∑ l ∈ S, 64*physicalGraphDefect p h (z l) (z l) :=
        Finset.sum_le_sum fun l _ ↦ maskResponse_scaled_defect_le npos p h hs (z l) l
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hD (by norm_num)

end YauGap.Selection
