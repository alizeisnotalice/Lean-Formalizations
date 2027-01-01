module
public import Gap.Core.Comparison.Average

/-! # Integrated cost of a nonnegative two-time error by Tonelli -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {σ : Measure X} [SFinite σ] {T R : ℝ}

theorem average_cost {J : ℝ × ℝ → X → ℝ≥0∞} (hJ : Measurable (Function.uncurry J))
    (hR : 0 ≤ R) (hp : ∀ᵐ x ∂σ, ∀ z > 1,
      (∫⁻ a in Iic (Real.log T), J (a,z) x) ≤ ENNReal.ofReal (R*z^2)) :
    average T (fun p => ∫⁻ x, J p x ∂σ) ≤ ENNReal.ofReal ((96/94 : ℝ)*R)*σ univ := by
  let M (p : ℝ × ℝ) := ∫⁻ x, J p x ∂σ
  have hm : Measurable M := hJ.lintegral_prod_right'
  have hh (z : ℝ) (hz : 1 < z) :
      (∫⁻ a in Iic (Real.log T), M (a,z)) ≤ ENNReal.ofReal (R*z^2)*σ univ := by
    have hq : Measurable (Function.uncurry (fun (a : ℝ) x => J (a,z) x)) :=
      hJ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    dsimp only [M]
    rw [lintegral_lintegral_swap hq.aemeasurable,← lintegral_const]
    exact lintegral_mono_ae (hp.mono fun x hx => hx z hz)
  let P (z : ℝ) := ENNReal.ofReal (96/z^97)
  have hP : Measurable P := by dsimp only [P]; fun_prop
  have hjoint : Measurable (Function.uncurry (fun a z => P z * M (a,z))) :=
    (hP.comp measurable_snd).mul hm
  change (∫⁻ a in Iic (Real.log T), ∫⁻ z in Ioi (1:ℝ), P z * M (a,z)) ≤ _
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  apply le_trans (b := movingPareto (fun z => ENNReal.ofReal (R*z^2))*σ univ)
  · unfold movingPareto
    rw [← lintegral_mul_const _ (by fun_prop)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hzM : Measurable (fun a : ℝ => M (a,z)) := hm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hzM,mul_assoc]
    exact mul_le_mul_right (hh z hz) _
  · rw [movingPareto_square hR]

end YauGap.Comparison
