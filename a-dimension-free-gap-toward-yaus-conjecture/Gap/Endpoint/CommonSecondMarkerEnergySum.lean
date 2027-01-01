module

public import Gap.Endpoint.CommonRetainedSecondMarker
public import Gap.Endpoint.WeakActivationEnergy

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The literal P:18 weak marker contraction and residual costs, summed
over the same physical dyadic amplitudes and original log-time law.
All three actual input energies are charged; not just the mass. -/
theorem common_second_marker_energy_sum (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s δ T C : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (I : Finset ℕ) (w : ℕ → ℝ → Amb n → ℝ) (dw : ℕ → ℝ → Amb n → Amb n)
    (W : ℕ → ℝ → Lp ℝ 2 (weighted ρ))
    (hW : ∀ i ∈ I, ∀ t ∈ Ioc 0 T, W i t =ᵐ[weighted ρ] w i t)
    (hw : ∀ i ∈ I, ∀ t ∈ Ioc 0 T, VolumeHOne (w i t) (dw i t))
    (hCost : (∑ i ∈ I,ENNReal.ofReal (amplitudeLevel i)^2*∫⁻ t,
      ENNReal.ofReal (‖W i t‖^2+s*(∫ x,‖dw i t x‖^2 ∂round n)+
        ∫ x,⟪A x (dw i t x),dw i t x⟫_ℝ ∂weighted ρ) ∂logTime T) ≤ ENNReal.ofReal C) :
    let F i t := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm (W i t)
    let V := weightedH2Value p
    let G := roundH2Gradient
    let E := physicalJetEnergy ρ A pair.1.continuous pair.2.1.continuous
    let Z := roundGraphCorrectedTensor A pair.2.1.continuous s
    let N := roundGraphNormalDefect A pair.2.1.continuous s
    (∑ i ∈ I,ENNReal.ofReal (amplitudeLevel i)^2 * ∫⁻ t,
      ENNReal.ofReal (‖V (F i t)‖^2+s*‖G (F i t)‖^2+E (G (F i t))) ∂logTime T) ≤ ENNReal.ofReal C ∧
    (∑ i ∈ I,ENNReal.ofReal (amplitudeLevel i)^2 * ∫⁻ t,
      ENNReal.ofReal (‖V (F i t)-W i t‖^2+s⁻¹*(‖Z ((-δ) • F i t)‖^2+
        ‖N ((-δ) • F i t)‖^2)) ∂logTime T) ≤ ENNReal.ofReal δ * ENNReal.ofReal C := by
  intro F V G E Z N
  let q i t := ‖W i t‖^2+s*(∫ x,‖dw i t x‖^2 ∂round n)+
        ∫ x,⟪A x (dw i t x),dw i t x⟫_ℝ ∂weighted ρ
  have htime : ∀ᵐ t ∂logTime T, t ∈ Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hLocal (i : ℕ) (hi : i ∈ I) (t : ℝ) (ht : t ∈ Ioc 0 T) :=
    weak_activation_resolvent_energy hn p pair hs hδ (W i t) (hW i hi t ht) (hw i hi t ht)
  refine ⟨le_trans (Finset.sum_le_sum fun i hi => mul_le_mul' le_rfl ?_) hCost,?_⟩
  · apply lintegral_mono_ae
    filter_upwards [htime] with t ht
    have h := hLocal i hi t ht
    apply ENNReal.ofReal_le_ofReal
    exact add_le_add (add_le_add h.2.1 (mul_le_mul_of_nonneg_left h.2.2.1 hs.le)) h.2.2.2.1
  · apply le_trans _ (mul_le_mul' le_rfl hCost)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_left_comm (ENNReal.ofReal δ),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply mul_le_mul' le_rfl
    apply lintegral_mono_ae
    filter_upwards [htime] with t ht
    have h := hLocal i hi t ht
    rw [← ENNReal.ofReal_mul hδ.le]
    apply ENNReal.ofReal_le_ofReal
    have hGrad : 0 ≤ ∫ x,‖dw i t x‖^2 ∂round n := integral_nonneg (fun _ => sq_nonneg _)
    refine h.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
    linarith only [mul_nonneg hs.le hGrad,sq_nonneg ‖W i t‖]

end YauGap.Endpoint
