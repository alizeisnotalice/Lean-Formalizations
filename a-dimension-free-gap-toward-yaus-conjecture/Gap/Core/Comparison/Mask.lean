module
public import Gap.Core.Comparison.Density

/-! # Domination by a restricted obstacle law including arbitrary Borel masks -/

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

variable {D t l : ℝ}

structure MaskAt (X : Set (Amb n)) (D : ℝ) (F : Amb n → ℝ) : Prop where
  hd : 0 ≤ D
  meas : Measurable F
  pos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ F x
  sup : ∀ x, ‖x‖ = Real.sqrt n → F x ≤ D
  van : ∀ x, ‖x‖ = Real.sqrt n → x ∉ X → F x = 0

theorem MaskAt.charge {X : Set (Amb n)} (m : MaskAt X D F) : Charge F :=
  ⟨m.meas,⟨D,fun x hx => (abs_of_nonneg (m.pos x hx)).le.trans (m.sup x hx)⟩,m.pos⟩

theorem Band.finite : IsFiniteMeasure B.law := by
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*B.p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  exact isFiniteMeasure_of_le _ (obstacleMeasure_bound hn B.p h B.hs.le B.hε.le B.hb B.u B.q B.hq B.hu)

theorem Band.mask_le (ht : t ∈ Ioc 0 T) (hw : Charge w) (he : raw w = B.law)
    (m : MaskAt (B.central t) D F) :
    raw (w*F) ≤ ENNReal.ofReal D • B.law.restrict (B.central t) := by
  have hm := B.measurable_central ht
  rw [raw_mul hw m.meas,he,← withDensity_const,← withDensity_indicator hm]
  apply withDensity_mono
  filter_upwards [obstacleMeasure_support B.p h B.u b] with x hx
  by_cases hxt : x ∈ B.central t
  · rw [indicator_of_mem hxt]
    exact ENNReal.ofReal_le_ofReal (m.sup x hx)
  · rw [indicator_of_notMem hxt,m.van x hx hxt,ENNReal.ofReal_zero]

theorem heat_raw (hf : Charge f) (hl : 0 < l) (x : Amb n) :
    heatApply (kernel n) l f x = measureHeat (raw f) l x := by
  rw [heatApply,ite_eq_right hl.ne',measureHeat,raw,
    integral_withDensity_eq_integral_toReal_smul hf.meas.ennreal_ofReal (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [round_support n] with y hy
  rw [ENNReal.toReal_ofReal (hf.pos _ hy),smul_eq_mul,mul_comm]

theorem Band.mask_heat (ht : t ∈ Ioc 0 T) (hw : Charge w) (he : raw w = B.law)
    (m : MaskAt (B.central t) D F) (hl : 0 < l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    heatApply (kernel n) l (w*F) x ≤ D*measureHeat (B.law.restrict (B.central t)) l x := by
  let : IsFiniteMeasure B.law := B.finite
  have hh : ∀ᵐ x ∂B.law.restrict (B.central t), ‖x‖ = Real.sqrt n :=
    ae_restrict_of_ae (obstacleMeasure_support B.p h B.u b)
  let : IsFiniteMeasure (ENNReal.ofReal D • B.law.restrict (B.central t)) := ⟨by
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hle := measureHeat_mono hn (Measure.ae_smul_measure hh _) (B.mask_le ht hw he m) hl hx
  rw [heat_raw (hw.mul m.charge) hl]
  unfold measureHeat at *
  rwa [integral_smul_measure,ENNReal.toReal_ofReal m.hd,smul_eq_mul] at hle

end YauGap.Comparison
