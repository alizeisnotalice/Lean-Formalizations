module

public import Gap.Angular.WeakCorrectedCurlInput
public import Gap.Angular.BoundedSobolevApprox

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

/-- Bounded physical Sobolev multiplication preserves the completed L²
space of symmetric tangent tensors. -/
theorem weakTensorScalarMul_exists (W : smoothTensorLTwoSpace n)
    {f : Amb n → ℝ} {df : Amb n → Amb n} (hf : VolumeHOne f df)
    {M : ℝ} (hM : 0 ≤ M) (hMbound : ∀ᵐ x ∂round n, |f x| ≤ M) :
    ∃ T : smoothTensorLTwoSpace n, (T : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n]
      fun x ↦ f x • (W : Lp (TensorCoordinates n) 2 (round n)) x := by
  let μ := round n
  let U : Lp (TensorCoordinates n) 2 μ := W
  obtain ⟨B,hB,φ,hφ,hφB,hφp,_,_⟩ := volumeHOne_bounded_approx hf hM hMbound
  obtain ⟨F,hF,hL⟩ := mem_closure_iff_seq_limit.mp W.property
  choose Wj hWj using hF
  have hWLim : Tendsto (fun j ↦ smoothSymTangentToLp (Wj j)) atTop (𝓝 U) :=
    hL.congr (fun j ↦ (hWj j).symm)
  let I := ContinuousLinearMap.id ℝ (TensorCoordinates n)
  let T j x := φ j x • I
  let A x := f x • I
  have hT (j : ℕ) : AEStronglyMeasurable (T j) μ :=
    (hφ j).continuous.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hA : AEStronglyMeasurable A μ := hf.1.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hTB (j : ℕ) : ∀ᵐ x ∂μ, ‖T j x‖ ≤ B := ae_of_all μ fun x ↦ by
    simp only [T,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans
      ((mul_one _).le.trans (hφB _ _))
  have hAB : ∀ᵐ x ∂μ, ‖A x‖ ≤ B := hMbound.mono fun x hx ↦ by
    simp only [A,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans
      ((mul_one _).le.trans (hx.trans hB))
  have hTA : ∀ᵐ x ∂μ, Tendsto (fun j ↦ T j x) atTop (𝓝 (A x)) :=
    hφp.mono fun x hx ↦ hx.smul tendsto_const_nhds
  let Vj j := lpFiber (T j) (hT j) B (hTB j) (smoothSymTangentToLp (Wj j))
  let V := lpFiber A hA B hAB U
  have hLim : Tendsto Vj atTop (𝓝 V) :=
    tendsto_lpFiber T A hT hA (hM.trans hB) hTB hAB hTA _ U hWLim
  have hVal : V =ᵐ[μ] fun x ↦ f x • U x := lpFiber_ae A hA B hAB U
  have hMemb (j : ℕ) : Vj j ∈ smoothTensorLTwoSpace n := by
    let Z := smoothTensorScalarMul (hφ j) (Wj j)
    have hZ : Vj j = smoothSymTangentToLp Z := by
      apply Lp.ext
      filter_upwards [lpFiber_ae (T j) (hT j) B (hTB j) (smoothSymTangentToLp (Wj j)),
        smoothSymTangentToLp_ae (Wj j),smoothSymTangentToLp_ae Z] with x hx hy hz
      change Vj j x = smoothSymTangentToLp Z x
      rw [show Vj j x = φ j x • smoothSymTangentToLp (Wj j) x from hx,hy,hz]
      exact (map_smul tensorCoordinates _ _).symm
    rw [hZ]
    exact (smoothTensorLTwo n Z).property
  have hv := (smoothTensorLTwoSpace_closed n).mem_of_tendsto hLim (Eventually.of_forall hMemb)
  exact ⟨⟨V,hv⟩,hVal⟩

end YauGap.Geometry
