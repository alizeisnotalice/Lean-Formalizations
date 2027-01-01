module

public import Gap.Recovery.BorelNormalHeat
public import Gap.Recovery.RotationTimeKernel

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Geometry Heat ProbabilityTheory
open scoped ContDiff

variable {n : ℕ} {R : Type*} [MeasurableSpace R]

/-- The true rotation heat of an arbitrary simultaneously Borel
ambient tensor source has a jointly Borel time and space representative. -/
theorem tensorRotationHeat_borel_family (hn : 0 < n)
    {P : R → Amb n → End n} (hP : Measurable (Function.uncurry P))
    {t : R → ℝ} (ht : Measurable t) :
    Measurable (fun p : R × Amb n => tensorRotationHeat hn (t p.1).toNNReal (P p.1) p.2) := by
  let Ω := R × Amb n
  let G := TensorRotationGroup n
  let K : Kernel Ω G := ⟨fun p => tensorHeatLaw n hn (t p.1).toNNReal,
    (tensorHeatLaw_measurable hn).comp (ht.comp measurable_fst)⟩
  have : IsMarkovKernel K := ⟨fun p => tensorHeatLaw_probability hn (t p.1).toNNReal⟩
  let j := fun p : Ω × G => (p.2 : End n)
  let x := fun p : Ω × G => p.1.2
  let q := fun p : Ω × G => rotateTensor p.2 (P p.1.1) p.1.2
  have hj : Measurable j := measurable_subtypeVal.comp measurable_snd
  have hx : Measurable x := measurable_fst.snd
  have hApply : Continuous (fun p : End n × Amb n => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hJx : Measurable (fun p => j p (x p)) := hApply.measurable.comp (hj.prodMk hx)
  have hstar : Measurable (fun p => star (j p)) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.measurable.comp hj
  have hPx := hP.comp (measurable_fst.fst.prodMk hJx)
  have hq : Measurable q := (hstar.mul hPx).mul hj
  exact (hq.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

theorem normalChargeTensor_borel_family {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {g : R → Amb n → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : R × Amb n => normalChargeTensor ρ A (g p.1) p.2) :=
  ((h.1.continuous.measurable.comp measurable_snd).mul hg).smul
    ((continuous_complement h.2.1.continuous).measurable.comp measurable_snd)

end YauGap.Recovery
