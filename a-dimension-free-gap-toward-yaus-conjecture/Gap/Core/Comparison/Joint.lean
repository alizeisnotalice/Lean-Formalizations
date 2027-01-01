module
public import Gap.Core.Comparison.Angles

/-! # Converting the nonnegative mixed charge integral to the round rotation coupling -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Metric InnerProductSpace
open scoped ENNReal
variable {D : Test n}

theorem pair_sphere (hn : 0 < n) (l : ℝ) (hf : Charge f) (hw : Charge w) (hD : Observable D) :
    pair hn l f w D = ENNReal.ofReal
      (∫ p, signedPair f w D (radial n p.1,p.2)
       ∂(Rotation.sphericalProbability (Amb n)).prod (tensorHeatLaw n hn l.toNNReal)) := by
  let S := sphere (0 : Amb n) 1
  let G := TensorRotationGroup n
  let omegaS := Rotation.sphericalProbability (Amb n)
  let μ := tensorHeatLaw n hn l.toNNReal
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn _
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let φ : S × G → Amb n × G := Prod.map (radial n) id
  have hc : Continuous φ := (continuous_radial n).prodMap continuous_id
  have hmap : (omegaS.prod μ).map φ = (round n).prod μ := by
    rw [← Measure.map_prod_map omegaS μ (continuous_radial n).measurable measurable_id, Measure.map_id]
    rfl
  rw [pair_joint hn l hf hw hD,← hmap,lintegral_map (measurable_pair hf hw hD) hc.measurable]
  have hi : Integrable (signedPair f w D ∘ φ) (omegaS.prod μ) := by
    obtain ⟨M,hM⟩ := hf.bdd
    obtain ⟨N,hN⟩ := hw.bdd
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hD.cont.comp hc).continuousOn
    apply Integrable.of_bound ((signed_measurable hf hw hD).comp hc.measurable).aestronglyMeasurable
      (M*N*C)
    apply ae_of_all
    intro z
    have hx : ‖(φ z).1‖ = Real.sqrt n := norm_radial z.1
    have h1 := hM _ hx
    have h2 := hN (((φ z).2 : End n) (φ z).1) (by rw [Unitary.norm_map,hx])
    have h3 := hC z (mem_univ _)
    have h4 := (abs_nonneg _).trans h1
    have h5 := (abs_nonneg _).trans h2
    rw [Function.comp_apply,signedPair,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) h4) h3 (norm_nonneg _) (mul_nonneg h4 h5)
  have hn' (p : S × G) := signed_nonneg hf hw hD (φ p) (norm_radial p.1)
  exact (lintegral_congr (μ := omegaS.prod μ) (fun p => (hn' p).2.symm)).trans
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p => (hn' p).1)).symm

end YauGap.Comparison
