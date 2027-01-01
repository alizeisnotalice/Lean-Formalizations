module

public import Gap.Geometry.TensorHeatGeneratorContinuity
public import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

/-- Integration against a time-dependent genuine rotation probability
is jointly continuous in time and a continuous compact-space parameter. -/
theorem rotation_integral_joint_continuous (hn : 0 < n)
    {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X × TensorRotationGroup n → F} (hf : Continuous f) :
    Continuous (fun p : ℝ × X ↦
      ∫ g, f (p.2,g) ∂tensorHeatLaw n hn (Real.toNNReal p.1)) := by
  let c (x : X) : C(TensorRotationGroup n,F) := ⟨fun g ↦ f (x,g),hf.comp
    (continuous_const.prodMk continuous_id)⟩
  have hc : Continuous c := ContinuousMap.continuous_of_continuous_uncurry c hf
  let I (p : ℝ × X) := ∫ g, c p.2 g ∂tensorHeatLaw n hn (Real.toNNReal p.1)
  change Continuous I
  rw [continuous_iff_continuousAt]
  intro p
  let J (q : ℝ × X) := ∫ g, c p.2 g ∂tensorHeatLaw n hn (Real.toNNReal q.1)
  have hJ : Continuous J := (tensorHeatLaw_integral_continuous hn (c p.2).continuous).comp continuous_fst
  have hDiff : Continuous (fun q : ℝ × X ↦ c q.2 - c p.2) :=
    (hc.comp continuous_snd).sub continuous_const
  have hC : Continuous (fun q : ℝ × X ↦ ‖c q.2 - c p.2‖) :=
    (continuous_norm (E := C(TensorRotationGroup n,F))).comp hDiff
  have hb (q : ℝ × X) : ‖I q - J q‖ ≤ ‖c q.2 - c p.2‖ := by
    let μ := tensorHeatLaw n hn (Real.toNNReal q.1)
    have := tensorHeatLaw_probability hn (Real.toNNReal q.1)
    have hi (x : X) :
        Integrable (fun g ↦ c x g) μ :=
      (c x).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ‖(∫ g, c q.2 g ∂μ) - ∫ g,c p.2 g ∂μ‖ ≤ _
    rw [← integral_sub (hi q.2) (hi p.2)]
    change ‖∫ g, (c q.2-c p.2) g ∂μ‖ ≤ _
    simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ)
        (Eventually.of_forall (fun g ↦ ContinuousMap.norm_coe_le_norm (c q.2-c p.2) g)))
  have ht : Tendsto (fun q ↦ I q-J q) (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ ↦ norm_nonneg _) hb
    have h0 : ‖c p.2 - c p.2‖ = 0 := by
      rw [sub_self]
      exact (norm_zero (E := C(TensorRotationGroup n,F)))
    rw [← h0]
    exact (hC.continuousAt (x := p)).tendsto
  have he (q : ℝ × X) : I q = (I q-J q)+J q := by abel
  have hEq : I p = J p := rfl
  change Tendsto I (𝓝 p) (𝓝 (I p))
  simpa only [← he,zero_add,← hEq] using ht.add ((hJ.continuousAt (x := p)).tendsto)

theorem tensorRotationHeat_joint_continuous (hn : 0 < n)
    {V : Amb n → End n} (hV : Continuous V) :
    Continuous (fun p : ℝ × Amb n ↦ tensorRotationHeat hn (Real.toNNReal p.1) V p.2) := by
  exact rotation_integral_joint_continuous hn ((continuous_rotateTensor_joint hV).comp continuous_swap)

end YauGap.Geometry
