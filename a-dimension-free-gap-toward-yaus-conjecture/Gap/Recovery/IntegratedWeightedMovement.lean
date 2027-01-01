module

public import Gap.Recovery.DyadicWeightedMovement
public import Gap.Recovery.RotationOccupationMean

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Endpoint Selection
open scoped ENNReal ContDiff Interval Topology

variable {n : ℕ}

theorem occupationMovement_continuous {f : Amb n → ℝ} (hf : Continuous f)
    (x : RoundSupport n) (a : Amb n) : Continuous (occupationMovement f x a) := by
  have hInv : Continuous (fun g : TensorRotationGroup n => ((g⁻¹ : TensorRotationGroup n) : End n)) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
  exact (hf.comp (hInv.clm_apply continuous_const)).mul
    (((continuous_subtypeVal.clm_apply continuous_const).sub continuous_const).norm.pow 2)

theorem occupationMovement_nonneg {f : Amb n → ℝ}
    (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x) (x : RoundSupport n) (a : Amb n)
    (g : TensorRotationGroup n) : 0 ≤ occupationMovement f x a g :=
  mul_nonneg (hf₀ _ (roundPullback g x).property) (sq_nonneg _)

theorem dyadicStepSize_eq_pow (m : ℕ) (t : ℝ) : dyadicStepSize m t = t*(1/2:ℝ)^m := by
  induction m generalizing t with
  | zero => simp [dyadicStepSize]
  | succ m ih =>
    change dyadicStepSize m (t/2) = _
    rw [ih,pow_succ]
    ring

theorem dyadicStepSize_tendsto_zero (t : ℝ) :
    Tendsto (fun m => dyadicStepSize m t) atTop (𝓝 0) := by
  simp_rw [dyadicStepSize_eq_pow]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).const_mul t

theorem ofReal_sq_half (x : ℝ) (hx : 0 ≤ x) :
    (ENNReal.ofReal (x^2)) ^ (1/2 : ℝ) = ENNReal.ofReal x := by
  rw [ENNReal.ofReal_pow hx, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Time-integrated movement of any unit director under the actual heat
rotation weighted by a positive spherical source. The numerical bound
depends only on the integrated heat budget `B`, uniformly in dimension
and the starting point and director. -/
theorem actual_integrated_weighted_movement (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x)
    {B : ℝ} (hB : 0 ≤ B)
    (hJ : ∀ x : RoundSupport n, Endpoint.roundHeatPrimitive n l f x.1 ≤ B)
    (x : RoundSupport n) {a : Amb n} (ha : ‖a‖ = 1) :
    (∫ t in 0..l, ∫ g, occupationMovement f x a g ∂tensorHeatLaw n hn (Real.toNNReal t)) ≤
      256*l*B := by
  let W := occupationMovement f x a
  let F := fun g => ENNReal.ofReal (W g)
  let H := fun t => ∫ g, W g ∂tensorHeatLaw n hn (Real.toNNReal t)
  have hc : Continuous W := occupationMovement_continuous hf.continuous x a
  have h0 : ∀ g, 0 ≤ W g := occupationMovement_nonneg hf₀ x a
  have hH : Continuous H := tensorHeatLaw_integral_continuous hn hc
  have hN (t : ℝ) : 0 ≤ H t := integral_nonneg h0
  have hProbe (t : ℝ) : rotationHeatProbe hn t F 1 = ENNReal.ofReal (H t) := by
    let _ : IsProbabilityMeasure (tensorHeatLaw n hn t.toNNReal) := tensorHeatLaw_probability hn t.toNNReal
    let μ := tensorHeatLaw n hn t.toNNReal
    let _ : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t.toNNReal
    let _ : IsFiniteMeasureOnCompacts μ :=
      ⟨fun K _ => (measure_mono (μ := μ) (subset_univ K)).trans_lt
        (by rw [measure_univ]; exact ENNReal.one_lt_top)⟩
    unfold rotationHeatProbe
    simp only [one_mul]
    exact (ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
      (ae_of_all μ h0)).symm
  change (∫ t in 0..l, H t) ≤ _
  apply le_of_forall_pos_le_add
  intro e he
  let ε := e/(1+256*l)
  have hε : 0 < ε := div_pos he (by positivity)
  obtain ⟨γ,hγ,hD⟩ := actual_dyadic_weighted_movement hn hl hf hf₀ hB hε hJ
  obtain ⟨r,hr,hClose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hH.continuousOn) (ε/l) (div_pos hε hl)
  have hSmall : ∀ᶠ m in atTop, dyadicStepSize m l < min γ r :=
    (dyadicStepSize_tendsto_zero l).eventually (Iio_mem_nhds (lt_min hγ hr))
  obtain ⟨m, hm⟩ := hSmall.exists
  let δ := dyadicStepSize m l
  let N := dyadicStepCount m
  have hδ : 0 < δ := dyadicStepSize_pos m hl
  have hL : (N:ℝ)*δ = l := dyadicStepCount_mul_size m l
  have hQ := left_rectangle_quadrature (f := H) hδ N hH.continuousOn (ε := ε/l) (by
    intro j hj t ht
    let A : ℝ := (j:ℝ)*δ
    let C : ℝ := (((j+1:ℕ):ℝ)*δ)
    have hA : 0 ≤ A := by positivity
    have hC : C ≤ l := hL ▸ mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hj) hδ.le
    have hdist : dist A t < r := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1)]
      apply lt_of_le_of_lt _ ((lt_min_iff.mp hm).2)
      have heq : C = A+δ := by dsimp [C,A]; push_cast; ring
      linarith only [ht.2,heq]
    have hV := hClose A ⟨hA,ht.1.trans (ht.2.trans hC)⟩
      t ⟨hA.trans ht.1,ht.2.trans hC⟩ hdist
    exact (by simpa only [Real.dist_eq] using hV.le))
  rw [hL,mul_div_cancel₀ _ hl.ne'] at hQ
  have hDy := hD m ((lt_min_iff.mp hm).1) x a ha
  rw [actual_dyadic_rotation_occupation_mean hn hl hc.measurable.ennreal_ofReal] at hDy
  change (∑ j ∈ Finset.range N, ENNReal.ofReal δ * rotationHeatProbe hn ((j:ℝ)*δ) F 1) ≤ _ at hDy
  simp only [hProbe] at hDy
  change (∑ j ∈ Finset.range N, ENNReal.ofReal δ * ENNReal.ofReal (H ((j:ℝ)*δ))) ≤ _ at hDy
  simp_rw [← ENNReal.ofReal_mul hδ.le] at hDy
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hδ.le (hN _))] at hDy
  have hNum₁ : (ENNReal.ofReal (16384*l^2)) ^ (1/2:ℝ) = ENNReal.ofReal (128*l) := by
    rw [show (16384:ℝ)*l^2 = (128*l)^2 by ring,ofReal_sq_half _ (by positivity)]
  have hNum₂ : (2*(ENNReal.ofReal (B+ε))^2) ^ (1/2:ℝ) ≤ ENNReal.ofReal (2*(B+ε)) := by
    rw [← ofReal_sq_half (2*(B+ε)) (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_pow]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact mul_le_mul_left (by norm_num : (2:ℝ≥0∞) ≤ 2^2) _
  rw [hNum₁] at hDy
  have hBound := hDy.trans (mul_le_mul_right hNum₂ (ENNReal.ofReal (128*l)))
  rw [← ENNReal.ofReal_mul (by positivity), show (128*l)*(2*(B+ε)) = 256*l*(B+ε) by ring] at hBound
  have hh : (∑ j ∈ Finset.range N, δ * H ((j:ℝ)*δ)) ≤ 256*l*(B+ε) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hBound
  have heq : (1+256*l)*ε = e := by
    dsimp [ε]
    rw [mul_div_cancel₀ _ (by positivity : 1+256*l ≠ 0)]
  have hh' := (abs_le.mp hQ).1
  nlinarith only [hh,hh',heq]

end YauGap.Recovery
