module

public import Gap.Recovery.IntegratedWeightedMovement
public import Gap.Angular.RoundAngleComparison

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Endpoint Selection Metric InnerProductSpace
open scoped ENNReal ContDiff Interval InnerProductSpace

variable {n : ℕ}

theorem inverse_rotation_norm_diff (g : TensorRotationGroup n) (a : Amb n) :
    ‖((g⁻¹ : TensorRotationGroup n) : End n) a - a‖ = ‖(g : End n) a - a‖ := by
  let U := Unitary.linearIsometryEquiv g
  have hg : Unitary.linearIsometryEquiv (g⁻¹ : TensorRotationGroup n) = U.symm := by
    rw [map_inv]
    rfl
  change ‖Unitary.linearIsometryEquiv g⁻¹ a - a‖ = ‖U a - a‖
  rw [hg, ← U.norm_map (U.symm a - a),map_sub, U.apply_symm_apply, norm_sub_rev]

theorem rotationForward_movement_eq (hn : 0 < n) (t : ℝ)
    (f : Amb n → ℝ) (x : RoundSupport n) (a : Amb n) :
    (∫ g : TensorRotationGroup n, f ((g : End n) x.1) * ‖(g : End n) a-a‖^2
      ∂tensorHeatLaw n hn t.toNNReal) =
    ∫ g, occupationMovement f x a g ∂tensorHeatLaw n hn t.toNNReal := by
  let μ := tensorHeatLaw n hn t.toNNReal
  let I : TensorRotationGroup n ≃ᵐ TensorRotationGroup n := by
    have hIm : Measurable (fun g : TensorRotationGroup n => g⁻¹) := by
      have hc : Continuous (fun g : TensorRotationGroup n => ((g⁻¹ : TensorRotationGroup n) : End n)) :=
        (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
      exact (continuous_induced_rng.mpr hc).measurable
    exact ⟨Equiv.inv _,hIm,hIm⟩
  have hm : MeasurePreserving I μ μ := ⟨I.measurable,roundRotationHeatLaw_map_inv hn t⟩
  let F := fun g : TensorRotationGroup n => f ((g : End n) x.1) * ‖(g : End n) a-a‖^2
  change (∫ g,F g ∂μ) = _
  rw [← hm.integral_comp I.measurableEmbedding F]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change f ((g⁻¹ : TensorRotationGroup n).val x.1) *
      ‖((g⁻¹ : TensorRotationGroup n) : End n) a-a‖^2 =
      f ((g⁻¹ : TensorRotationGroup n).val x.1) * ‖(g : End n) a-a‖^2
    rw [inverse_rotation_norm_diff]

theorem actual_integrated_weighted_movement_forward (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x)
    {B : ℝ} (hB : 0 ≤ B)
    (hJ : ∀ x : RoundSupport n, Endpoint.roundHeatPrimitive n l f x.1 ≤ B)
    (x : RoundSupport n) {a : Amb n} (ha : ‖a‖ = 1) :
    (∫ t in l/2..l, ∫ g : TensorRotationGroup n,
       f ((g : End n) x.1) * ‖(g : End n) a-a‖^2 ∂tensorHeatLaw n hn (Real.toNNReal t)) ≤
      256*l*B := by
  simp_rw [rotationForward_movement_eq hn]
  have hC := tensorHeatLaw_integral_continuous hn (occupationMovement_continuous hf.continuous x a)
  have hF (t : ℝ) : 0 ≤ ∫ g, occupationMovement f x a g ∂tensorHeatLaw n hn t.toNNReal :=
    integral_nonneg (occupationMovement_nonneg hf₀ x a)
  have hE := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hC.intervalIntegrable 0 (l/2)) (hC.intervalIntegrable (l/2) l)
  have h₁ := intervalIntegral.integral_nonneg (μ := volume) (show 0 ≤ l/2 by positivity) (fun t _ => hF t)
  have h₂ := actual_integrated_weighted_movement hn hl hf hf₀ hB hJ x ha
  linarith only [hE,h₁,h₂]

/-- The annulus movement row for a normalized point and any probability
sample of normals. The row bound uses only the positive heat primitive. -/
theorem actual_annulus_sampled_movement (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x)
    {B : ℝ} (hB : 0 ≤ B)
    (hJ : ∀ x : RoundSupport n, Endpoint.roundHeatPrimitive n l f x.1 ≤ B)
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hMass : ∑ i, p i = 1)
    (ν : ι → Amb n) (hν : ∀ i, ‖ν i‖ = 1) (x : sphere (0 : Amb n) 1) :
    (∫ t in l/2..l, ∫ g : TensorRotationGroup n, f ((g : End n) (radial n x)) *
      (∑ i, p i * (‖x.1 - (g : End n) x.1‖^2 + ‖ν i - (g : End n) (ν i)‖^2))
      ∂tensorHeatLaw n hn t.toNNReal) ≤ 512*l*B := by
  let y : RoundSupport n := ⟨radial n x,norm_radial x⟩
  let K := fun (a : Amb n) (t : ℝ) => ∫ g : TensorRotationGroup n,
    f ((g : End n) y.1) * ‖(g : End n) a - a‖^2 ∂tensorHeatLaw n hn t.toNNReal
  have hK (a : Amb n) : Continuous (K a) := by
    unfold K
    simp_rw [rotationForward_movement_eq hn]
    exact tensorHeatLaw_integral_continuous hn (occupationMovement_continuous hf.continuous y a)
  have hKBound (a : Amb n) (ha : ‖a‖ = 1) : (∫ t in l/2..l, K a t) ≤ 256*l*B :=
    actual_integrated_weighted_movement_forward hn hl hf hf₀ hB hJ y ha
  have hx : ‖x.1‖ = 1 := by simpa only [mem_sphere_iff_norm,sub_zero] using x.property
  have hRow (t : ℝ) :
      (∫ g : TensorRotationGroup n, f ((g : End n) (radial n x)) *
        (∑ i, p i * (‖x.1 - (g : End n) x.1‖^2 + ‖ν i - (g : End n) (ν i)‖^2))
        ∂tensorHeatLaw n hn t.toNNReal) = ∑ i, p i * (K x.1 t+K (ν i) t) := by
    let μ := tensorHeatLaw n hn t.toNNReal
    let _ : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t.toNNReal
    let _ : IsFiniteMeasureOnCompacts μ :=
      ⟨fun s _ => (measure_mono (μ := μ) (subset_univ s)).trans_lt (by rw [measure_univ]; exact ENNReal.one_lt_top)⟩
    let Q := fun a (g : TensorRotationGroup n) => f ((g : End n) y.1) * ‖(g : End n) a - a‖^2
    have hQ (a : Amb n) : Integrable (Q a) μ := by
      have hG (b : Amb n) : Continuous (fun g : TensorRotationGroup n => (g : End n) b) :=
        continuous_subtypeVal.clm_apply continuous_const
      exact ((hf.continuous.comp (hG y.1)).mul (((hG a).sub continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he (g : TensorRotationGroup n) :
        f ((g : End n) (radial n x)) *
        (∑ i, p i * (‖x.1 - (g : End n) x.1‖^2 + ‖ν i - (g : End n) (ν i)‖^2)) =
          ∑ i, p i * (Q x.1 g + Q (ν i) g) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sub_rev x.1, norm_sub_rev (ν i)]
      dsimp [Q,y]
      ring
    simp_rw [he]
    have hI (i : ι) : Integrable (fun g => p i * (Q x.1 g + Q (ν i) g)) μ :=
      ((hQ x.1).add (hQ (ν i))).const_mul _
    rw [integral_finsetSum _ (fun i _ => hI i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    have hAdd : (∫ g, Q x.1 g + Q (ν i) g ∂μ) =
        (∫ g, Q x.1 g ∂μ) + (∫ g, Q (ν i) g ∂μ) := integral_add (hQ x.1) (hQ (ν i))
    rw [hAdd]
  simp_rw [hRow]
  rw [intervalIntegral.integral_finsetSum]
  · calc
      _ = ∑ i, p i * ((∫ t in l/2..l, K x.1 t) + (∫ t in l/2..l, K (ν i) t)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
          ((hK x.1).intervalIntegrable _ _) ((hK (ν i)).intervalIntegrable _ _)]
      _ ≤ ∑ i, p i * (512*l*B) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith only [hKBound x.1 hx,hKBound (ν i) (hν i)]) (hp i)
      _ = _ := by rw [← Finset.sum_mul,hMass,one_mul]
  · intro i _
    exact (((hK x.1).add (hK (ν i))).const_mul (p i)).intervalIntegrable _ _

end YauGap.Recovery
