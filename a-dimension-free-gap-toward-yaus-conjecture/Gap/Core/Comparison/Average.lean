module
public import Gap.Core.Comparison.Occupation

/-! # Positive logarithmic time and Pareto comparison -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal

def average (T : ℝ) (F : ℝ × ℝ → ℝ≥0∞) :=
  ∫⁻ a in Iic (Real.log T), movingPareto (fun z => F (a,z))

theorem average_add {T : ℝ} {L R E : ℝ × ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hc : C ≠ ⊤)
    (hE : Measurable E)
    (hl : ∀ a ∈ Iic (Real.log T), ∀ z > 1, L (a,z) ≤ C * R (a,z) + E (a,z)) :
    average T L ≤ C * average T R + average T E := by
  let P (z : ℝ) := ENNReal.ofReal (96/z^97)
  have hp : Measurable P := by dsimp only [P]; fun_prop
  let ν := volume.restrict (Ioi (1:ℝ))
  have hm : Measurable (fun a : ℝ => movingPareto (fun z => E (a,z))) :=
    ((hp.comp measurable_snd).mul hE).lintegral_prod_right' (ν := ν)
  rw [average,average,average,← lintegral_const_mul' _ _ hc,← lintegral_add_right _ hm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with a ha
  have he : Measurable (fun z => P z * E (a,z)) :=
    hp.mul (hE.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ z, P z*L (a,z) ∂ν) ≤ C*(∫⁻ z, P z*R (a,z) ∂ν)+(∫⁻ z, P z*E (a,z) ∂ν)
  rw [← lintegral_const_mul' _ _ hc,← lintegral_add_right _ he]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact (mul_le_mul_right (hl a ha z hz) (P z)).trans_eq (by rw [mul_add,mul_left_comm])

end YauGap.Comparison
