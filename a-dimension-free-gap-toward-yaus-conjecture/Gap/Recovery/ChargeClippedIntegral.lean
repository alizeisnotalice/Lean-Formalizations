module

public import Gap.Recovery.ChargeClippedEnergy
public import Gap.Recovery.HilbertDisplacementEnergy

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry
open scoped ContDiff Topology

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The clipped field in (M:35) has the localized mass and gradient budget
of the untruncated field and the extra cutoff cost proportional to (K^2). -/
theorem clipped_charge_field_integral
    {β : Amb n → ℝ} {v : Amb n → V} (hβ : ContDiff ℝ ∞ β) (hv : ContDiff ℝ ∞ v)
    (hBounds : ∀ᵐ x ∂round n, 0 ≤ β x ∧ β x ≤ 1)
    {K s t : ℝ} (hK : 0 < K) (hs : 0 < s) (ht : 0 < t) :
    let Y := fun y => β y • radialDetector K (v y)
    let B := {x | 0 < β x}
    (s/t)*(∫ x, ‖Y x‖^2 ∂round n) ≤ (s/t)*(∫ x in B, ‖v x‖^2 ∂round n) ∧
      s*(∫ x, fixedSpaceGradientEnergy Y x ∂round n) ≤
        8*K^2*s*(∫ x, ‖gradS β x‖^2 ∂round n) + 8*s*(∫ x in B, fixedSpaceGradientEnergy v x ∂round n) := by
  let Y := fun x => β x • radialDetector K (v x)
  let B := {x | 0 < β x}
  have hB : MeasurableSet B := measurableSet_lt measurable_const hβ.continuous.measurable
  have hY : ContDiff ℝ ∞ Y := hβ.smul ((radialDetector_contDiff hK).comp hv)
  have hV := (Smoothing.round_param n).integrable (hv.continuous.norm.pow 2)
  have hI : Integrable (fun x => ‖gradS β x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((contDiff_gradS hβ).continuous.norm.pow 2)
  have hDV := (Smoothing.round_param n).integrable (fixedSpaceGradientEnergy_continuous hv)
  have hL : (∫ x, ‖Y x‖^2 ∂round n) ≤ ∫ x, B.indicator (fun x => ‖v x‖^2) x ∂round n := by
    refine integral_mono_ae ((Smoothing.round_param n).integrable (hY.continuous.norm.pow 2)) (hV.indicator hB) ?_
    filter_upwards [hBounds] with x hx
    change ‖Y x‖^2 ≤ B.indicator (fun y => ‖v y‖^2) x
    refine (clipped_charge_field_pointwise hβ hv hK hx.1).1.trans ?_
    by_cases h : x ∈ B
    · rw [indicator_of_mem h]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [hx.1,hx.2,mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
    · have hβx : β x = 0 := le_antisymm (le_of_not_gt h) hx.1
      simp [indicator_of_notMem h,hβx]
  have hE : (∫ x, fixedSpaceGradientEnergy Y x ∂round n) ≤
      ∫ x, (8*K^2)*‖gradS β x‖^2 + 8*B.indicator (fixedSpaceGradientEnergy v) x ∂round n := by
    refine integral_mono_ae ((Smoothing.round_param n).integrable (fixedSpaceGradientEnergy_continuous hY))
      ((hI.const_mul (8*K^2)).add ((hDV.indicator hB).const_mul 8)) ?_
    filter_upwards [hBounds] with x hx
    change fixedSpaceGradientEnergy Y x ≤ _
    refine (clipped_charge_field_pointwise hβ hv hK hx.1).2.trans ?_
    change (8*K^2)*‖gradS β x‖^2 + (8*β x^2)*fixedSpaceGradientEnergy v x ≤ _
    apply add_le_add_right
    by_cases h : x ∈ B
    · rw [indicator_of_mem h]
      have hβx : β x^2 ≤ 1 := by nlinarith only [hx.1,hx.2,mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
      have hV₀ : 0 ≤ fixedSpaceGradientEnergy v x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβx (by norm_num : (0:ℝ) ≤ 8)) hV₀).trans_eq (by ring)
    · have hβx : β x = 0 := le_antisymm (le_of_not_gt h) hx.1
      simp [indicator_of_notMem h,hβx]
  rw [integral_indicator hB] at hL
  have hIntAdd := integral_add (hI.const_mul (8*K^2)) ((hDV.indicator hB).const_mul (8:ℝ))
  change (∫ x,(8*K^2)*‖gradS β x‖^2 + 8*B.indicator (fixedSpaceGradientEnergy v) x ∂round n) = _ at hIntAdd
  rw [integral_const_mul,integral_const_mul,integral_indicator hB] at hIntAdd
  rw [hIntAdd] at hE
  refine ⟨mul_le_mul_of_nonneg_left hL (div_nonneg hs.le ht.le),?_⟩
  change s*(∫ x, fixedSpaceGradientEnergy Y x ∂round n) ≤
    8*K^2*s*(∫ x, ‖gradS β x‖^2 ∂round n) + 8*s*(∫ x in B, fixedSpaceGradientEnergy v x ∂round n)
  exact (mul_le_mul_of_nonneg_left hE hs.le).trans_eq (by ring)

end YauGap.Recovery
