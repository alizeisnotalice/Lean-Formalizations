module

public import Gap.Selection.CappedPotential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace YauGap.Selection

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem scalar_sq_le_of_primitive_diff (x y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (x-y)^2 ≤ 4*δ + (4/δ+2)*(potentialPrimitive x-potentialPrimitive y)^2 := by
  let a := potentialPrimitive x-potentialPrimitive y
  have hsq : 2*δ*|a| ≤ δ^2+a^2 := by
    have he := sq_nonneg (|a|-δ)
    rw [sub_sq, sq_abs] at he
    linarith only [he]
  have habs : |a| ≤ (δ^2+a^2)/(2*δ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*δ)).2
    linarith only [hsq]
  calc
    _ ≤ 8*|a|+2*a^2 := potentialPrimitive_sq_diff_le x y
    _ ≤ 8*((δ^2+a^2)/(2*δ))+2*a^2 := by linarith only [habs]
    _ = _ := by field_simp [hδ.ne']; ring

/-- Squared distance to a constant is controlled by the squared distance
after applying the capped primitive, with constants independent of the
probability measure and of the selected constant. -/
theorem integral_sq_le_of_primitive_diff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → ℝ) (c δ : ℝ) (hδ : 0 < δ)
    (hv : Integrable (fun x => (v x-c)^2) μ)
    (hF : Integrable (fun x => (potentialPrimitive (v x)-potentialPrimitive c)^2) μ) :
    (∫ x, (v x-c)^2 ∂μ) ≤
      4*δ + (4/δ+2)*(∫ x, (potentialPrimitive (v x)-potentialPrimitive c)^2 ∂μ) := by
  have hUpper :
      Integrable (fun x => 4*δ + (4/δ+2)*(potentialPrimitive (v x)-potentialPrimitive c)^2) μ :=
    (integrable_const _).add (hF.const_mul _)
  calc
    _ ≤ ∫ x, 4*δ + (4/δ+2)*(potentialPrimitive (v x)-potentialPrimitive c)^2 ∂μ :=
      integral_mono hv hUpper (fun x => scalar_sq_le_of_primitive_diff (v x) c hδ)
    _ = _ := by rw [integral_add (integrable_const _) (hF.const_mul _)]; simp [integral_const_mul]

/-- Use the normalization of the original response to lower bound its
capped amplitude integral at any positive scale. -/
theorem integral_scaled_cap_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (ha : Integrable (fun x => (a x)^2) μ) (hUnit : (∫ x, (a x)^2 ∂μ) = 1)
    (hCap : Integrable (fun x => (a x)^2 * min 1 (s*(a x)^2)) μ) :
    (3/4)*min 1 (s/4) ≤ ∫ x, (a x)^2 * min 1 (s*(a x)^2) ∂μ := by
  have hLower : Integrable (fun x => min 1 (s/4)*((a x)^2-1/4)) μ :=
    (ha.sub (integrable_const _)).const_mul _
  calc
    _ = ∫ x, min 1 (s/4)*((a x)^2-1/4) ∂μ := by
      rw [integral_const_mul, integral_sub ha (integrable_const _), hUnit]
      simp
      ring
    _ ≤ _ := integral_mono hLower hCap (fun x => scalar_scale_le_capped_amplitude hs (a x))

/-- Once a vanishing capped amplitude integral is available, the
normalization forces the positive scales to go to zero. -/
theorem tendsto_scale_zero_of_capped_integral
    {S : ℕ → Type*} [∀ i, MeasurableSpace (S i)]
    (μ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (μ i)]
    (a : ∀ i, S i → ℝ) (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i)
    (ha : ∀ i, Integrable (fun x => (a i x)^2) (μ i))
    (hUnit : ∀ i, (∫ x, (a i x)^2 ∂μ i) = 1)
    (hCap : ∀ i, Integrable (fun x => (a i x)^2*min 1 (s i*(a i x)^2)) (μ i))
    (hLimit : Tendsto (fun i => ∫ x, (a i x)^2*min 1 (s i*(a i x)^2) ∂μ i) atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hLower : 0 < (3/4 : ℝ)*min 1 (ε/4) := by positivity
  apply eventually_atTop.1
  filter_upwards [hLimit.eventually (gt_mem_nhds hLower)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs i)]
  by_contra h
  have hmin : min 1 (ε/4) ≤ min 1 (s i/4) := min_le_min le_rfl (by linarith [le_of_not_gt h])
  have hBound := integral_scaled_cap_lower (μ i) (a i) (s i) (hs i) (ha i) (hUnit i) (hCap i)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hmin (by norm_num)).trans hBound)) hi

/-- A common primitive constant can be removed in squared mean uniformly
over changing probability volumes. -/
theorem tendsto_sq_diff_of_capped_primitive
    {S : ℕ → Type*} [∀ i, MeasurableSpace (S i)]
    (μ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (μ i)]
    (v : ∀ i, S i → ℝ) (c : ℕ → ℝ)
    (hv : ∀ i, Integrable (fun x => (v i x-c i)^2) (μ i))
    (hF : ∀ i, Integrable (fun x => (potentialPrimitive (v i x)-potentialPrimitive (c i))^2) (μ i))
    (hLimit : Tendsto (fun i =>
      ∫ x, (potentialPrimitive (v i x)-potentialPrimitive (c i))^2 ∂μ i) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, (v i x-c i)^2 ∂μ i) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  let δ := ε/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 < 4/δ+2 := by positivity
  have hEvent : ∀ᶠ i in atTop,
      (4/δ+2)*(∫ x, (potentialPrimitive (v i x)-potentialPrimitive (c i))^2 ∂μ i) < ε/2 := by
    have h := hLimit.const_mul (4/δ+2)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (half_pos hε))
  apply eventually_atTop.1
  filter_upwards [hEvent] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  have h := integral_sq_le_of_primitive_diff (μ i) (v i) (c i) δ hδ (hv i) (hF i)
  dsimp only [δ] at h hi
  linarith only [h, hi]

/-- The summable amplitude estimate may choose a different dyadic level
at each input. Taking the limit over a fixed finite list before letting
the list increase preserves the tail bound. -/
theorem tendsto_zero_from_finite_dyadic_tails (mass upper : ℕ → ℝ)
    (error : ℕ → ℕ → ℝ) (hMass : ∀ i, 0 ≤ mass i)
    (hUpper : Tendsto upper atTop (𝓝 0))
    (hError : ∀ j, Tendsto (error j) atTop (𝓝 0))
    (hChoice : ∀ J ≥ 3, ∀ᶠ i in atTop,
      ∃ j ∈ Finset.Icc J (2*J), mass i ≤ upper J + error j i) :
    Tendsto mass atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨J, hJu, hJ₀⟩ := ((hUpper.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop (3 : ℕ))).exists
  let I := Finset.Icc J (2*J)
  have hEv : ∀ᶠ i in atTop, ∀ j ∈ I, error j i < ε/2 :=
    (eventually_all_finset I).2 (fun j _ => (hError j).eventually (gt_mem_nhds (half_pos hε)))
  apply eventually_atTop.1
  filter_upwards [hEv, hChoice J hJ₀] with i hi hiChoice
  obtain ⟨j, hj, hm⟩ := hiChoice
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hMass i)]
  linarith only [hm, hi j hj, hJu]

private theorem centered_probability_constant_bound
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → ℝ) (c : ℝ)
    (hL1 : Integrable v μ) (hL2 : Integrable (fun x => (v x)^2) μ)
    (hMean : (∫ x, v x ∂μ) = 0) :
    c^2 ≤ ∫ x, (v x-c)^2 ∂μ := by
  have h := integral_add (hL2.sub (hL1.const_mul (2*c))) (integrable_const (c^2))
  calc
    _ ≤ (∫ x, (v x)^2 ∂μ) + c^2 := le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))
    _ = _ := by
      rw [show (fun x => (v x-c)^2) = fun x => (v x)^2 - (2*c)*v x + c^2 by
        funext x
        ring]
      have h₁ := integral_sub hL2 (hL1.const_mul (2*c))
      simp only [Pi.add_apply, Pi.sub_apply] at h h₁
      rw [h, h₁, integral_const_mul, hMean]
      simp

private theorem integral_sq_le_centered_sq
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → ℝ) (c : ℝ)
    (hL2 : Integrable (fun x => (v x)^2) μ) (hDiff : Integrable (fun x => (v x-c)^2) μ) :
    (∫ x, (v x)^2 ∂μ) ≤ 2*(∫ x, (v x-c)^2 ∂μ) + 2*c^2 := by
  have hI : Integrable (fun x => 2*(v x-c)^2 + 2*c^2) μ :=
    (hDiff.const_mul _).add (integrable_const _)
  calc
    _ ≤ ∫ x, 2*(v x-c)^2 + 2*c^2 ∂μ := integral_mono hL2 hI (fun x => by
      nlinarith only [sq_nonneg (v x-2*c)])
    _ = _ := by rw [integral_add (hDiff.const_mul _) (integrable_const _)]; simp [integral_const_mul]

/-- Finish the volume norm limit from the common centered primitive trace.
Here the first probability is volume and the second is the stationary
probability used to center the original potential. -/
theorem tendsto_centered_volume_potential
    {S : ℕ → Type*} [∀ i, MeasurableSpace (S i)]
    (volumeLaw stressLaw : ∀ i, Measure (S i))
    [∀ i, IsProbabilityMeasure (volumeLaw i)] [∀ i, IsProbabilityMeasure (stressLaw i)]
    (v : ∀ i, S i → ℝ) (c : ℕ → ℝ)
    (hL1 : ∀ i, Integrable (v i) (stressLaw i))
    (hMeasureMean : ∀ i, (∫ x, v i x ∂stressLaw i) = 0)
    (hVolumeL2 : ∀ i, Integrable (fun x => (v i x)^2) (volumeLaw i))
    (hStressL2 : ∀ i, Integrable (fun x => (v i x)^2) (stressLaw i))
    (hVolumeDiff : ∀ i, Integrable (fun x => (v i x-c i)^2) (volumeLaw i))
    (hStressDiff : ∀ i, Integrable (fun x => (v i x-c i)^2) (stressLaw i))
    (hVolumePrimitive : ∀ i,
      Integrable (fun x => (potentialPrimitive (v i x)-potentialPrimitive (c i))^2) (volumeLaw i))
    (hStressPrimitive : ∀ i,
      Integrable (fun x => (potentialPrimitive (v i x)-potentialPrimitive (c i))^2) (stressLaw i))
    (hVolumeLimit : Tendsto (fun i =>
      ∫ x, (potentialPrimitive (v i x)-potentialPrimitive (c i))^2 ∂volumeLaw i) atTop (𝓝 0))
    (hStressLimit : Tendsto (fun i =>
      ∫ x, (potentialPrimitive (v i x)-potentialPrimitive (c i))^2 ∂stressLaw i) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, (v i x)^2 ∂volumeLaw i) atTop (𝓝 0) := by
  have hv := tendsto_sq_diff_of_capped_primitive volumeLaw v c hVolumeDiff hVolumePrimitive hVolumeLimit
  have ht := tendsto_sq_diff_of_capped_primitive stressLaw v c hStressDiff hStressPrimitive hStressLimit
  have hc : Tendsto (fun i => (c i)^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun i =>
      centered_probability_constant_bound (stressLaw i) (v i) (c i) (hL1 i) (hStressL2 i) (hMeasureMean i)) ht
  have hUpper : Tendsto (fun i => 2*(∫ x, (v i x-c i)^2 ∂volumeLaw i) + 2*(c i)^2)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hv.const_mul (2 : ℝ)).add (hc.const_mul (2 : ℝ))
  exact squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun i => integral_sq_le_centered_sq (volumeLaw i) (v i) (c i) (hVolumeL2 i) (hVolumeDiff i)) hUpper

end YauGap.Selection
