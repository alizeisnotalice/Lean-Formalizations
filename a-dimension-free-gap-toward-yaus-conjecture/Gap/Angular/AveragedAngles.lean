module

public import Gap.Angular.WeightedRotationMeasure
public import Gap.Angular.RotationRows

open MeasureTheory Filter

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem AngleSample.movementRight_reverse (z : AngleSample H) :
    z.reverse.movementRight = z.movementLeft := by
  simp [AngleSample.reverse, AngleSample.movementLeft, AngleSample.movementRight]

theorem AngleSample.movement_reverse (z : AngleSample H) : z.reverse.movement = z.movement := by
  simp only [AngleSample.movement, AngleSample.movementLeft_reverse, AngleSample.movementRight_reverse,
    min_comm]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def independentAverage
    (p : ι → ℝ) (q : κ → ℝ) (value : ι → κ → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * q j * value i j

theorem independentAverage_movement_reverse
    (p : ι → ℝ) (q : κ → ℝ) (z : ι → κ → AngleSample H) :
    independentAverage q p (fun j i ↦ (z i j).reverse.movement) =
      independentAverage p q (fun i j ↦ (z i j).movement) := by
  simp only [independentAverage, AngleSample.movement_reverse]
  rw [Finset.sum_comm]
  simp only [mul_comm (q _) (p _)]

/-- The averaged angular pointwise inequality with the symmetric, smaller
movement error. The weights are the two independent endpoint laws. -/
theorem independentAverage_angle_le
    (p : ι → ℝ) (q : κ → ℝ) (z : ι → κ → AngleSample H)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    independentAverage p q (fun i j ↦ (z i j).bivectorAngle) ≤
      2 * independentAverage p q (fun i j ↦ (z i j).rotationalAngle) +
        8 * independentAverage p q (fun i j ↦ (z i j).movement) := by
  unfold independentAverage
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (z i j).angle_le (mul_nonneg (hp i) (hq j))
  linarith only [h]

theorem independentAverage_movement_le_left
    (p : ι → ℝ) (q : κ → ℝ) (z : ι → κ → AngleSample H) (left : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hqMass : (∑ j, q j) = 1)
    (hleft : ∀ i j, (z i j).movementLeft = left i) :
    independentAverage p q (fun i j ↦ (z i j).movement) ≤ ∑ i, p i * left i :=
  weighted_label_row_le p q _ left hp hq hqMass (fun i j ↦
    (min_le_left _ _).trans_eq (hleft i j))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Schur step in a form that can use the expected angular factors after
integrating out the normal labels. -/
theorem integral_angular_comparison
    (μ : Measure Ω) (F G leftAngle rightAngle error : Ω → ℝ) (M U V : ℝ)
    (hM : 0 ≤ M) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hF : ∀ᵐ a ∂μ, 0 ≤ F a) (hG : ∀ᵐ a ∂μ, 0 ≤ G a)
    (hError : ∀ᵐ a ∂μ, 0 ≤ error a)
    (hpoint : ∀ᵐ a ∂μ, rightAngle a ≤ 2 * leftAngle a + 8 * error a)
    (hleft : Integrable (fun a ↦ (F a * G a) * leftAngle a) μ)
    (hright : Integrable (fun a ↦ (F a * G a) * rightAngle a) μ)
    (hf : MemLp (fun a ↦ F a * Real.sqrt (error a)) 2 μ)
    (hg : MemLp (fun a ↦ G a * Real.sqrt (error a)) 2 μ)
    (hFL : (∫ a, (F a * Real.sqrt (error a))^2 ∂μ) ≤ M * U^2)
    (hGR : (∫ a, (G a * Real.sqrt (error a))^2 ∂μ) ≤ M * V^2) :
    (∫ a, (F a * G a) * rightAngle a ∂μ) ≤
      2 * (∫ a, (F a * G a) * leftAngle a ∂μ) + 8 * M * U * V := by
  let f : Ω → ℝ := fun a ↦ F a * Real.sqrt (error a)
  let g : Ω → ℝ := fun a ↦ G a * Real.sqrt (error a)
  have habs : Integrable (fun a ↦ |f a| * |g a|) μ := by
    have hf' : MemLp (fun a ↦ |f a|) 2 μ := by simpa only [Real.norm_eq_abs] using hf.norm
    have hg' : MemLp (fun a ↦ |g a|) 2 μ := by simpa only [Real.norm_eq_abs] using hg.norm
    exact memLp_one_iff_integrable.mp (hf'.mul hg')
  have hfg : ∀ᵐ a ∂μ, |f a| * |g a| = (F a * G a) * error a := by
    filter_upwards [hF, hG, hError] with a ha hb he
    simp only [f, g, abs_of_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)),
      abs_of_nonneg (mul_nonneg hb (Real.sqrt_nonneg _))]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt he]
  have hi := habs.congr hfg
  have hs : (∫ a, (F a * G a) * error a ∂μ) ≤ M * U * V := by
    rw [← integral_congr_ae hfg]
    calc
      _ ≤ Real.sqrt (∫ a, f a ^ 2 ∂μ) * Real.sqrt (∫ a, g a ^ 2 ∂μ) :=
        integral_abs_mul_le_sqrt_mul_sqrt hf hg
      _ ≤ Real.sqrt (M * U^2) * Real.sqrt (M * V^2) := by gcongr
      _ = _ := by
        rw [Real.sqrt_mul hM, Real.sqrt_mul hM, Real.sqrt_sq hU, Real.sqrt_sq hV,
          mul_mul_mul_comm, Real.mul_self_sqrt hM]
        ring
  have hmono := integral_mono_ae hright ((hleft.const_mul 2).add (hi.const_mul 8)) (by
    filter_upwards [hF, hG, hpoint] with a ha hb hp
    change _ ≤ 2 * ((F a * G a) * leftAngle a) + 8 * ((F a * G a) * error a)
    have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg ha hb)
    linarith only [hh])
  change (∫ a, _ ∂μ) ≤ (∫ a, 2 * ((F a * G a) * leftAngle a) + 8 * ((F a * G a) * error a) ∂μ) at hmono
  rw [integral_add (hleft.const_mul 2) (hi.const_mul 8), integral_const_mul, integral_const_mul] at hmono
  linarith only [hmono, hs]

end YauGap
