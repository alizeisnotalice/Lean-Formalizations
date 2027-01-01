module

public import Gap.Geometry.RoundRoughSemigroup

/-! # Joint continuity of the genuine tensor flow down to time zero -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Metric
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem tensorHeatLaw_integral_joint_continuous (hn : 0 < n) {X F : Type*}
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X × TensorRotationGroup n → F} (hf : Continuous f) :
    Continuous (fun p : ℝ × X => ∫ g, f (p.2,g) ∂tensorHeatLaw n hn (Real.toNNReal p.1)) := by
  apply continuous_iff_continuousAt.mpr
  intro p₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  let U := fun x g => ‖f (x,g) - f (p₀.2,g)‖
  have hU : Continuous (Function.uncurry U) :=
    (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).norm
  have hUnif : ∀ᶠ x in 𝓝 p₀.2, ∀ g : TensorRotationGroup n, U x g < ε/2 := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually (K := (univ : Set (TensorRotationGroup n)))
      (P := fun x g => U x g < ε/2) (x₀ := p₀.2) (fun g _ => by
        have hh := hU.continuousAt (x := (p₀.2,g))
        have h0 : U p₀.2 g < ε/2 := by simp only [U,sub_self,norm_zero]; positivity
        exact hh.eventually (gt_mem_nhds h0))
    exact h.mono fun x hx g => hx g (mem_univ _)
  let V := fun r : ℝ => ∫ g : TensorRotationGroup n, f (p₀.2,g) ∂tensorHeatLaw n hn (Real.toNNReal r)
  have hV : Continuous V := tensorHeatLaw_integral_continuous hn (hf.comp (continuous_const.prodMk continuous_id))
  have hVV : ∀ᶠ r in 𝓝 p₀.1, ‖V r-V p₀.1‖ < ε/2 := by
    simpa only [dist_eq_norm] using (Metric.continuousAt_iff'.mp hV.continuousAt) (ε/2) (half_pos hε)
  filter_upwards [continuous_snd.continuousAt.eventually hUnif, continuous_fst.continuousAt.eventually hVV]
    with p hp hpt
  let μ := tensorHeatLaw n hn (Real.toNNReal p.1)
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn _
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  have hi (x : X) : Integrable (fun g => f (x,g)) μ :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hBound : ‖(∫ g, f (p.2,g) ∂μ) - V p.1‖ ≤ ε/2 := by
    change ‖(∫ g, f (p.2,g) ∂μ) - ∫ g, f (p₀.2,g) ∂μ‖ ≤ _
    rw [← integral_sub (hi _) (hi _)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h := integral_mono_ae ((hi p.2).sub (hi p₀.2)).norm (integrable_const (ε/2))
      (ae_of_all μ fun g => (hp g).le)
    simpa only [Pi.sub_apply,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using h
  change dist (∫ g, f (p.2,g) ∂μ) (V p₀.1) < ε
  rw [dist_eq_norm]
  have hh := dist_triangle (∫ g, f (p.2,g) ∂μ) (V p.1) (V p₀.1)
  simp only [dist_eq_norm] at hh
  exact hh.trans_lt (by linarith)

theorem tensorRotationHeat_joint_continuous (hn : 0 < n)
    {V : Amb n → End n} (hV : Continuous V) :
    Continuous (fun p : ℝ × Amb n => tensorRotationHeat hn (Real.toNNReal p.1) V p.2) := by
  have hC : Continuous (fun p : Amb n × TensorRotationGroup n => rotateTensor p.2 V p.1) :=
    (continuous_rotateTensor_joint hV).comp continuous_swap
  exact tensorHeatLaw_integral_joint_continuous hn hC

theorem scalarRotationHeat_joint_continuous (hn : 0 < n) {f : Amb n → ℝ} (hf : Continuous f) :
    Continuous (fun p : ℝ × Amb n => scalarRotationHeat hn (Real.toNNReal p.1) f p.2) := by
  have hC : Continuous (fun p : Amb n × TensorRotationGroup n => f ((p.2 : End n) p.1)) :=
    hf.comp ((continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst)
  exact tensorHeatLaw_integral_joint_continuous hn hC

theorem roundRoughHeat_joint_continuous (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => roundRoughHeat hn (Real.toNNReal p.1) V p.2) := by
  let a : ℝ := (n : ℝ)+1
  let q := fun t : ℝ => Real.exp (2*a*((Real.toNNReal t : NNReal) : ℝ)/(n : ℝ))
  have hq : Continuous q := by
    let J := NNReal.continuous_coe.comp continuous_real_toNNReal
    exact Real.continuous_exp.comp ((J.const_mul (2*a)).div_const (n : ℝ))
  have hqt := hq.comp (continuous_fst (X := ℝ) (Y := Amb n))
  have hP := scalarRotationHeat_joint_continuous hn (contDiff_roundTensorTrace hV).continuous
  exact (hqt.smul (tensorRotationHeat_joint_continuous hn hV.continuous)).add
    ((((continuous_const.sub hqt).mul continuous_const).mul hP).smul
      (contDiff_proj.continuous.comp continuous_snd))

end YauGap.Geometry
