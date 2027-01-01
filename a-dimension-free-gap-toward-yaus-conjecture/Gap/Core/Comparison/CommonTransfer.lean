module
public import Gap.Core.Comparison.CommonRow

/-! # Changing the angle at the restricted end, with any unrestricted bounded charge -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  (S : CommonPhysicalSources hn p h s ι)

variable {D c C η T r : ℝ} {F : ℝ → Amb n → ℝ}

theorem common_error_meas (hn : 0 < n) (h : SmoothPair ρ A) (η r : ℝ)
    (hw : Charge w) (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (fun t => error hn η (r*t) A (w*F t))) := by
  have hf : Measurable (Function.uncurry (fun z : ℝ × Amb n => w*F z.1)) :=
    (hw.meas.comp measurable_snd).mul (hm.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd))
  exact error_measurable hn h η (measurable_const.mul measurable_fst) measurable_snd hf

theorem common_total_error (m : CommonMask S c C T D F) (hη : 0 < η) (hr : r ∈ Ioc 0 1)
    (hw : Charge w) (he : raw w = S.law) (hf : Charge f) :
    (∫⁻ t, (∫⁻ x, error hn η (r*t) A (w*F t) x ∂raw f) ∂logTime T) ≤
      ENNReal.ofReal (comparisonCost η D c C*s*r^gainExponent)*raw f univ := by
  let : IsFiniteMeasure (raw f) := hf.finite
  rw [lintegral_lintegral_swap (common_error_meas hn h η r hw m.meas).aemeasurable,
    ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [raw_support f] with x hx
  exact common_total_row S m hη hr hw he hx

theorem common_replace (m : CommonMask S c C T D F) (hη : 0 < η) (hr : r ∈ Ioc 0 1)
    (hw : Charge w) (he : raw w = S.law) (hf : Charge f) :
    (∫⁻ t, pair hn (r*t) f (w*F t) (exteriorLoss A) ∂logTime T) ≤
    ENNReal.ofReal (1+η)*(∫⁻ t, pair hn (r*t) f (w*F t) (tangentLoss A) ∂logTime T) +
      ENNReal.ofReal (comparisonCost η D c C*s*r^gainExponent)*raw f univ := by
  let : IsFiniteMeasure (raw f) := hf.finite
  have hm : Measurable (fun t => ∫⁻ x, error hn η (r*t) A (w*F t) x ∂raw f) :=
    (common_error_meas hn h η r hw m.meas).lintegral_prod_right'
  refine le_trans ?_ (add_le_add le_rfl (common_total_error S m hη hr hw he hf))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_right _ hm]
  apply lintegral_mono_ae
  filter_upwards [ae_time T] with t ht
  have hq := hw.mul (m.mask _ ht).charge
  rw [pair_comm hn _ hf hq (exterior_obs hn h),pair_comm hn _ hf hq (tangent_obs hn h)]
  exact pair_replace_raw hn h hη (r*t) hq hf rfl

end YauGap.Comparison
