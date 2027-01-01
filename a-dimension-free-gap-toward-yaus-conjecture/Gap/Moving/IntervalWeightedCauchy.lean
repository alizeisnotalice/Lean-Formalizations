module

public import Gap.Moving.SpatialTimeTransport

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

/-- Cauchy–Schwarz on a compact interval with a strictly positive scalar weight. -/
theorem interval_weighted_cauchy {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hGp : ∀ l ∈ Icc a b, 0 < G l) :
    (∫ l in a..b, F l)^2 ≤ (∫ l in a..b, G l)*(∫ l in a..b, (F l)^2/G l) := by
  rcases hab.eq_or_lt with hab | hab
  · subst b
    simp
  have hFi : IntervalIntegrable F volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab.le]
  have hGi : IntervalIntegrable G volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab.le]
  have hQi : IntervalIntegrable (fun l => (F l)^2/G l) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact (hF.pow 2).div hG (fun l hl => (hGp l hl).ne')
  let N := ∫ l in a..b, F l
  let M := ∫ l in a..b, G l
  let E := ∫ l in a..b, (F l)^2/G l
  have hM : 0 < M := by
    apply intervalIntegral.integral_pos hab
    · exact hG
    · intro l hl
      exact (hGp l (Ioc_subset_Icc_self hl)).le
    · exact ⟨a,⟨le_rfl,hab.le⟩,hGp a ⟨le_rfl,hab.le⟩⟩
  let α := N/M
  have h := intervalIntegral.integral_nonneg (μ := volume) hab.le
      (f := fun l => (F l-α*G l)^2/G l) (fun l hl => div_nonneg (sq_nonneg _) (hGp l hl).le)
  have he : (∫ l in a..b, (F l-α*G l)^2/G l) = E+α^2*M-2*α*N := by
    calc
      _ = ∫ l in a..b, (F l)^2/G l + α^2*G l - (2*α)*F l := by
        apply intervalIntegral.integral_congr
        intro l hl
        rw [uIcc_of_le hab.le] at hl
        field_simp [(hGp l hl).ne']
        <;> ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (hQi.add (hGi.const_mul _)) (hFi.const_mul _),
          intervalIntegral.integral_add hQi (hGi.const_mul _),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rw [he] at h
  change N^2 ≤ M*E
  have hp := mul_nonneg hM.le h
  dsimp only [α] at hp
  have hEq : M*(E+(N/M)^2*M-2*(N/M)*N) = M*E-N^2 := by field_simp [hM.ne']; ring
  rw [hEq] at hp
  linarith only [hp]

end YauGap.Moving
