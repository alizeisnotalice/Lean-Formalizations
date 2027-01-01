module
public import Gap.Core.Comparison.Reversal

/-! # Nonnegative mixed angular integrals and their exact symmetry -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {D : Test n} {l : ℝ}

structure Charge (f : Amb n → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ M : ℝ, Bounded M f
  pos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x

structure Observable (D : Test n) : Prop where
  cont : Continuous (Function.uncurry D)
  pos : ∀ x, ‖x‖ = Real.sqrt n → ∀ g, 0 ≤ D x g
  symm : Reversible D

theorem exterior_obs (hn : 0 < n) (h : SmoothPair ρ A) : Observable (exteriorLoss A) :=
  ⟨continuous_exteriorLoss h,fun _ hx g => (losses_range hn h hx g).2.1,exterior_reversible A⟩

theorem tangent_obs (hn : 0 < n) (h : SmoothPair ρ A) : Observable (tangentLoss A) :=
  ⟨continuous_loss h,fun _ hx g => (losses_range hn h hx g).1.1,tangent_reversible h⟩

def pairWeight (f w : Amb n → ℝ) (D : Test n) (p : Amb n × TensorRotationGroup n) : ℝ≥0∞ :=
  ENNReal.ofReal (f p.1)*ENNReal.ofReal (w ((p.2 : End n) p.1) * D p.1 p.2)

theorem measurable_pair (hf : Charge f) (hw : Charge w) (hD : Observable D) :
    Measurable (pairWeight f w D) := by
  have hR : Continuous (fun p : Amb n × TensorRotationGroup n => (p.2 : End n) p.1) :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst
  exact (hf.meas.comp measurable_fst).ennreal_ofReal.mul
    (((hw.meas.comp hR.measurable).mul hD.cont.measurable).ennreal_ofReal)

def pair (hn : 0 < n) (l : ℝ) (f w : Amb n → ℝ) (D : Test n) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (row hn l w D x) ∂round n

theorem pair_joint (hn : 0 < n) (l : ℝ) (hf : Charge f) (hw : Charge w) (hD : Observable D) :
    pair hn l f w D =
    ∫⁻ z, pairWeight f w D z ∂(round n).prod (tensorHeatLaw n hn l.toNNReal) := by
  let μ := tensorHeatLaw n hn l.toNNReal
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn _
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  rw [lintegral_prod _ (measurable_pair hf hw hD).aemeasurable]
  obtain ⟨M,hM⟩ := hw.bdd
  apply lintegral_congr_ae
  filter_upwards [round_support n] with x hx
  have hi := row_int hn l hw.meas hM hx (continuous_slice hD.cont x)
  have hp (g : TensorRotationGroup n) : 0 ≤ w ((g : End n) x)*D x g :=
    mul_nonneg (hw.pos _ (by rw [Unitary.norm_map,hx])) (hD.pos _ hx _)
  rw [row,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  exact (lintegral_const_mul _ (((hw.meas.comp (cont_action x).measurable).mul
    (continuous_slice hD.cont x).measurable).ennreal_ofReal)).symm

theorem pair_comm (hn : 0 < n) (l : ℝ) (hf : Charge f) (hw : Charge w) (hD : Observable D) :
    pair hn l f w D = pair hn l w f D := by
  let μ := tensorHeatLaw n hn l.toNNReal
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn _
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  rw [pair_joint hn l hf hw hD,pair_joint hn l hw hf hD]
  have hrev := preserves_rev hn l.toNNReal
  have he := lintegral_map (μ := (round n).prod μ) (measurable_pair hw hf hD) hrev.measurable
  rw [hrev.map_eq] at he
  rw [he]
  apply lintegral_congr_ae
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (round_support n)] with z hz
  obtain ⟨x,g⟩ := z
  change ‖x‖ = Real.sqrt n at hz
  simp only [pairWeight,rev,inverse_action,hD.symm _ hz g,
    ENNReal.ofReal_mul (hf.pos x hz),
    ENNReal.ofReal_mul (hw.pos ((g : End n) x) (by rw [Unitary.norm_map,hz]))]
  exact mul_left_comm _ _ _

end YauGap.Comparison
