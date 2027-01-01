module
public import Gap.Core.Comparison.Expenditure

/-! # Summable replacement error with a freely chosen relative loss -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {hn : 0 < n} {h : SmoothPair ρ A} {ε b c C T : ℝ}
  (B : Band hn h s ε b M c C T)

variable {η D : ℝ} {F : ℝ → Amb n → ℝ}

structure MovingMask (D : ℝ) (F : ℝ → Amb n → ℝ) : Prop where
  hm : Measurable (Function.uncurry F)
  bd : ∀ t ∈ Ioc 0 T, MaskAt (B.central t) D (F t)

def movingError (hn : 0 < n) (η : ℝ) (A : Amb n → End n) (w : Amb n → ℝ)
    (F : ℝ → Amb n → ℝ) (p : ℝ × ℝ) :=
  error hn η (p.2*Real.exp p.1) A (w*F (Real.exp p.1))

theorem movingError_measurable (hn : 0 < n) (h : SmoothPair ρ A) (η : ℝ)
    (hw : Charge w) (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (movingError hn η A w F)) := by
  let X := (ℝ × ℝ) × Amb n
  let t (z : X) := Real.exp z.1.1
  have ht : Measurable t := Real.continuous_exp.measurable.comp (measurable_fst.comp measurable_fst)
  have hl : Measurable (fun z : X => z.1.2*t z) := (measurable_snd.comp measurable_fst).mul ht
  have hwf : Measurable (Function.uncurry (fun z : X => w*F (t z))) :=
    (hw.meas.comp measurable_snd).mul (hm.comp ((ht.comp measurable_fst).prodMk measurable_snd))
  exact error_measurable hn h η hl measurable_snd hwf

def budget (η D c C : ℝ) := errorCoeff η D C*(145*residence c C+1)

theorem budget_nonneg (hη : 0 < η) (hD : 0 ≤ D) (hc : 0 < c) (hcc : c ≤ C) :
    0 ≤ budget η D c C := by
  have := residence_nonneg hc hcc
  have := hc.trans_le hcc
  unfold budget errorCoeff bandHeatConstant
  positivity

theorem Band.total_error (hη : 0 < η) (hw : Charge w) (he : raw w = B.law)
    (m : MovingMask B D F) :
    average T (fun p => ∫⁻ x, movingError hn η A w F p x ∂B.law) ≤
      ENNReal.ofReal ((96/94 : ℝ)*(budget η D c C*s))*B.law univ := by
  let : IsFiniteMeasure B.law := B.finite
  have hD := (m.bd T ⟨B.hT,le_rfl⟩).hd
  have hb := budget_nonneg hη hD B.hc B.hcc
  apply average_cost (movingError_measurable hn h η hw m.hm) (mul_nonneg hb B.hs.le)
  filter_upwards [obstacleMeasure_support B.p h B.u b] with x hx
  intro z hz
  have hK : 0 ≤ errorCoeff η D C*s := by
    have := B.hs
    have := B.Cpos
    unfold errorCoeff bandHeatConstant
    positivity
  have hs := B.envelope_budget hz.le hK hx
  rw [show budget η D c C*s = errorCoeff η D C*s*(145*residence c C+1) by unfold budget; ring]
  refine le_trans ?_ hs
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with a ha
  have ht : Real.exp a ∈ Ioc 0 T := ⟨Real.exp_pos _, (Real.le_log_iff_exp_le B.hT).mp ha⟩
  exact B.error_bound hη ht hz.le hw he (m.bd _ ht) hx

end YauGap.Comparison
