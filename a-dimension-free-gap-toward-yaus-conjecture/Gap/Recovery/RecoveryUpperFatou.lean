module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A normalized time average may take the input limsup at each fixed
fraction while keeping a uniform bound in the displacement tolerance.
This is the limit step for (M:30), with the near contribution proportional
to that tolerance at each fixed averaging interval. -/
theorem limsup_averaged_probability_of_fixed_tolerance
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (P : ℕ → ℝ≥0∞) (tail : ℝ → ℕ → Ω → ℝ≥0∞) {B M : ℝ≥0∞}
    (hB : B ≠ ∞) (hM : M ≠ ∞) {d₀ C : ℝ} (hd₀ : 0 < d₀) (hC : 0 ≤ C)
    (hMeas : ∀ d ∈ Ioo 0 d₀, ∀ i, Measurable (tail d i))
    (hMass : ∀ d ∈ Ioo 0 d₀, ∀ i, tail d i ≤ᵐ[ν] fun _ => M)
    (hLim : ∀ d ∈ Ioo 0 d₀, ∀ᵐ r ∂ν, limsup (fun i => tail d i r) atTop ≤ B)
    (hSplit : ∀ d ∈ Ioo 0 d₀, ∀ i,
      P i ≤ (∫⁻ r, tail d i r ∂ν) + ENNReal.ofReal (C*d)) :
    limsup P atTop ≤ B := by
  have hAv (d : ℝ) (hd : d ∈ Ioo 0 d₀) : limsup P atTop ≤ B+ENNReal.ofReal (C*d) := by
    have hF := limsup_lintegral_le (μ := ν) (fun _ => M) (hMeas d hd) (hMass d hd) (by simpa using hM)
    have hb : (∫⁻ r, limsup (fun i => tail d i r) atTop ∂ν) ≤ B := by
      simpa using (lintegral_mono_ae (hLim d hd))
    calc
      _ ≤ limsup (fun i => (∫⁻ r, tail d i r ∂ν) + ENNReal.ofReal (C*d)) atTop :=
        limsup_le_limsup (Eventually.of_forall (hSplit d hd))
      _ ≤ limsup (fun i => ∫⁻ r, tail d i r ∂ν) atTop + limsup (fun _ : ℕ => ENNReal.ofReal (C*d)) atTop :=
        ENNReal.limsup_add_le _ _
      _ ≤ _ := by rw [limsup_const]; exact add_le_add_left (hF.trans hb) _
  apply forall_gt_iff_le.mp
  intro L hL
  obtain ⟨A,hBA,hAL⟩ := exists_between hL
  have hA := ne_top_of_lt hAL
  let ε := A.toReal-B.toReal
  have hε : 0 < ε := sub_pos.mpr ((ENNReal.toReal_lt_toReal hB hA).2 hBA)
  let d := min (d₀/2) (ε/(C+1))
  have hD : d ∈ Ioo 0 d₀ :=
    ⟨lt_min (by positivity) (div_pos hε (by positivity)),
      (min_le_left _ _).trans_lt (by linarith only [hd₀])⟩
  have hCd : C*d ≤ ε := by
    have h := mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith) hD.1.le
    have he : d*(C+1) ≤ ε := (le_div_iff₀ (by positivity : 0 < C+1)).1 (min_le_right _ _)
    nlinarith only [h,he]
  have hEq : B+ENNReal.ofReal (C*d) ≤ A := by
    rw [← ENNReal.ofReal_toReal hB,← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hC hD.1.le),
      ← ENNReal.ofReal_toReal hA]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [ε] at hCd; linarith only [hCd])
  exact ((hAv d hD).trans hEq).trans_lt hAL

end YauGap.Recovery
