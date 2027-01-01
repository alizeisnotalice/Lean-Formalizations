module

public import Gap.Geometry.TensorHeatSemigroup

/-! # Norm contraction and Jensen's inequality for the geometric rotation heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem vectorRotationHeat_normSq (hn : 0 < n) (t : NNReal)
    {Y : Amb n → Amb n} (hY : Continuous Y) (x : Amb n) :
    ‖vectorRotationHeat hn t Y x‖ ^ 2 ≤ scalarRotationHeat hn t (fun y => ‖Y y‖ ^ 2) x := by
  let μ := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let G := fun g : TensorRotationGroup n => Y ((g : End n) x)
  have hC : Continuous G := hY.comp (continuous_subtypeVal.clm_apply continuous_const)
  have hN : Continuous (fun g => ‖G g‖) := hC.norm
  have hi : Integrable (fun g => ‖G g‖) μ :=
    hN.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq : Integrable (fun g => ‖G g‖ ^ 2) μ :=
    (hN.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : ‖vectorRotationHeat hn t Y x‖ ≤ ∫ g, ‖G g‖ ∂μ := by
    unfold vectorRotationHeat
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    exact ae_of_all _ fun g => Unitary.norm_map (star g) (G g)
  have hn' : 0 ≤ ∫ g, ‖G g‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hJ := weighted_square_jensen (μ := μ) (k := fun _ => 1) (f := fun g => ‖G g‖)
    (integrable_const 1) (ae_of_all _ fun _ => zero_le_one)
    (by simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul])
    (by simpa only [one_mul] using hi) (by simpa only [one_mul] using hq)
  simp only [one_mul] at hJ
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans hJ

theorem gradS_scalarRotationHeat_normSq (hn : 0 < n) (t : NNReal)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (x : Amb n) :
    ‖gradS (scalarRotationHeat hn t f) x‖ ^ 2 ≤
      scalarRotationHeat hn t (fun y => ‖gradS f y‖ ^ 2) x := by
  rw [gradS_rotationHeat hn t hf]
  exact vectorRotationHeat_normSq hn t (contDiff_gradS hf).continuous x

end YauGap.Geometry
