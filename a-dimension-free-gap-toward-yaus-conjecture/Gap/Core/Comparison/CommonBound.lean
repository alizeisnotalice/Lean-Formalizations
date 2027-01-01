module
public import Gap.Core.Comparison.CommonLaw

/-! # The small-time comparison applies to the finite common obstacle law -/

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

variable {t D C c T r η l : ℝ}

theorem heat_mask {X : Set (Amb n)} (hm : MeasurableSet X) (hw : Charge w)
    (m : MaskAt X D F) (hn : 0 < n) (hl : 0 < l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    heatApply (kernel n) l (w*F) x ≤ D*measureHeat ((raw w).restrict X) l x := by
  have hle : raw (w*F) ≤ ENNReal.ofReal D • (raw w).restrict X := by
    rw [raw_mul hw m.meas,← withDensity_const,← withDensity_indicator hm]
    apply withDensity_mono
    filter_upwards [raw_support w] with y hy
    by_cases hyt : y ∈ X
    · rw [indicator_of_mem hyt]
      exact ENNReal.ofReal_le_ofReal (m.sup y hy)
    · rw [indicator_of_notMem hyt,m.van y hy hyt,ENNReal.ofReal_zero]
  let : IsFiniteMeasure (raw w) := hw.finite
  have hh : ∀ᵐ x ∂(raw w).restrict X, ‖x‖ = Real.sqrt n := ae_restrict_of_ae (raw_support w)
  let : IsFiniteMeasure (ENNReal.ofReal D • (raw w).restrict X) := ⟨by
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hm' := measureHeat_mono hn (Measure.ae_smul_measure hh _) hle hl hx
  rw [heat_raw (hw.mul m.charge) hl]
  unfold measureHeat at *
  rwa [integral_smul_measure,ENNReal.toReal_ofReal m.hd,smul_eq_mul] at hm'

def restrictedCoeff (D C : ℝ) := D*(24*C*Real.exp 1935000)

theorem slice_measurable {v : ℝ → Amb n → ℝ} (hv : Measurable (Function.uncurry v)) (t : ℝ) :
    Measurable (v t) := hv.comp ((show Measurable (fun _ : Amb n => t) from measurable_const).prodMk measurable_id)

theorem common_mask_fraction (hs : 0 < s) (hc : 0 < c) (hcc : c ≤ C)
    (ht : 0 < t) (htU : 2*t ≤ S.U) (hsmall : C*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hη : 0 < η) (hr : r ∈ Ioc 0 1) (hw : Charge w) (he : raw w = S.law)
    (m : MaskAt (centralBand c C s S.scale t) D F) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    error hn η (r*t) A (w*F) x ≤ ENNReal.ofReal
      ((mixedFactor η (restrictedCoeff D C)*s*r^gainExponent)*
        Real.exp (-(rate*(distBand c C s S.scale t x)^2))) := by
  have hV : Measurable (S.scale t) :=
    slice_measurable (v := S.scale) (S.scale_joint_measurable hs.le) t
  have hm : MeasurableSet (centralBand c C s S.scale t) :=
    (measurableSet_le measurable_const hV).inter (measurableSet_le hV measurable_const)
  have hH : 0 ≤ restrictedCoeff D C := by
    have := hc.trans_le hcc
    unfold restrictedCoeff
    exact mul_nonneg m.hd (by positivity)
  apply fraction_error hn h hη hs hH ht hr (hw.mul m.charge) (distBand c C s S.scale t) _ hx
  intro l hl y hy
  apply (heat_mask hm hw m hn hl.1 hy).trans
  rw [he]
  apply (mul_le_mul_of_nonneg_left (S.restricted_band_heat hs hc hcc ht htU hsmall hl hy) m.hd).trans_eq
  unfold restrictedCoeff distBand firstExponent
  simp only [mul_assoc]

end YauGap.Comparison
