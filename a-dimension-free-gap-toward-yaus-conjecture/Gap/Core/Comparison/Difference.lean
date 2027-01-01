module
public import Gap.Core.Comparison.Pair

/-! # The positive comparison error, measurable also for moving Borel charges -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {η : ℝ}
  {D : Test n} {t : X → ℝ} {x : X → Amb n} {q : X → Amb n → ℝ}

def error (hn : 0 < n) (η l : ℝ) (A : Amb n → End n) (w : Amb n → ℝ) (x : Amb n) :=
  ENNReal.ofReal (row hn l w (exteriorLoss A) x - (1+η)*row hn l w (tangentLoss A) x)

theorem row_measurable (hn : 0 < n) (hD : Observable D) (ht : Measurable t)
    (hx : Measurable x) (hq : Measurable (Function.uncurry q)) :
    Measurable (fun r => row hn (t r) (q r) D (x r)) := by
  have ha : Measurable (fun p : X × TensorRotationGroup n => (p.2 : End n) (x p.1)) := by
    have hm : Continuous (fun z : TensorRotationGroup n × Amb n => (z.1 : End n) z.2) :=
      (continuous_subtypeVal.comp continuous_fst).clm_apply continuous_snd
    exact hm.measurable.comp (measurable_snd.prodMk (hx.comp measurable_fst))
  have hd := hD.cont.measurable.comp ((hx.comp (measurable_fst (β := TensorRotationGroup n))).prodMk
    measurable_snd)
  exact (rotation_integral_measurable hn ht
    ((hq.comp (measurable_fst.prodMk ha)).mul hd).stronglyMeasurable).measurable

theorem error_measurable (hn : 0 < n) (h : SmoothPair ρ A) (η : ℝ) (ht : Measurable t)
    (hx : Measurable x) (hq : Measurable (Function.uncurry q)) :
    Measurable (fun r => error hn η (t r) A (q r) (x r)) :=
  ((row_measurable hn (exterior_obs hn h) ht hx hq).sub (measurable_const.mul
    (row_measurable hn (tangent_obs hn h) ht hx hq))).ennreal_ofReal

theorem pair_replace (hn : 0 < n) (h : SmoothPair ρ A) (hη : 0 < η) (l : ℝ)
    (hf : Charge f) (hw : Charge w) :
    pair hn l f w (exteriorLoss A) ≤
      ENNReal.ofReal (1+η) * pair hn l f w (tangentLoss A) +
        ∫⁻ x, ENNReal.ofReal (w x)*error hn η l A f x ∂round n := by
  rw [pair_comm hn l hf hw (exterior_obs hn h),pair_comm hn l hf hw (tangent_obs hn h)]
  have hq : Measurable (Function.uncurry (fun _ : Amb n => f)) := hf.meas.comp measurable_snd
  have he : Measurable (fun x => ENNReal.ofReal (w x)*error hn η l A f x) :=
    hw.meas.ennreal_ofReal.mul (error_measurable hn h η measurable_const measurable_id hq)
  rw [pair,pair,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_right _ he]
  apply lintegral_mono
  intro x
  dsimp only [error]
  rw [mul_left_comm (ENNReal.ofReal (1+η)),← mul_add,← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+η)]
  apply mul_le_mul_right
  apply le_trans _ ENNReal.ofReal_add_le
  exact ENNReal.ofReal_le_ofReal (by linarith)

end YauGap.Comparison
