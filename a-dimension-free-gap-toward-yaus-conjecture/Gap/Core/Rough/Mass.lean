module
public import Gap.Core.Rough.Budget
public import Gap.Core.Transport.Vector
public import Gap.Core.Components.TimeMass

/-! # The time-integrated volume kernel is a contraction -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Rough
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Components
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Endpoint YauGap.Recovery
variable {B T r t D : ℝ} {V : MovingHeatLevel n}
  {hn : 0 < n} {F G : Path n} {N : ℝ → ℝ} {J K : JetLp n}
open YauGap.Transport

def kernelSum (n : ℕ) (r : ℝ) (x : Amb n) (q : ℝ × Amb n) :=
  primitiveKernel (r*Real.exp q.1) x q.2

theorem row_exact (hn : 0 < n) (hr : 0 < r) (a : ℝ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ y, primitiveKernel (r*Real.exp a) x y ∂round n) = ENNReal.ofReal (r*Real.exp a) := by
  rw [primitive_row hn (round_support n) r (Real.exp a) hx,primitiveMass]
  have he : (∫⁻ _l in Ioo 0 (r*Real.exp a), ENNReal.ofReal (1:ℝ)) =
      ENNReal.ofReal (r*Real.exp a) := by simp
  refine Eq.trans ?_ he
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
  exact congrArg ENNReal.ofReal (kernel_mass hn hl.1 hx)

theorem ticks_mass (hT : 0 < T) : (∫⁻ a, ENNReal.ofReal (Real.exp a) ∂ticks T) =
    ENNReal.ofReal T := by
  unfold ticks
  rw [show {a | Real.exp a ≤ T} = Iic (Real.log T) from
     Set.ext fun _ => (Real.le_log_iff_exp_le hT).symm,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic _) (ae_of_all _ Real.exp_nonneg),
    integral_exp_Iic, Real.exp_log hT]

theorem volume_schur (hn : 0 < n) (H : Window V T r) :
    Schur.Bounds (round n) (law T n) (kernelSum n r) 1 1 := by
  refine ⟨Transport.primitive_measurable
    (measurable_const.mul (Real.measurable_exp.comp (measurable_fst.comp measurable_snd)))
    measurable_fst (measurable_snd.comp measurable_snd),?_,?_⟩
  · filter_upwards [round_support n] with x hx
    have hm : Measurable (kernelSum n r x) :=
      Transport.primitive_measurable (measurable_const.mul (Real.measurable_exp.comp measurable_fst))
        measurable_const measurable_snd
    rw [lintegral_prod _ hm.aemeasurable]
    apply le_trans _ ((ticks_mass H.pos).le.trans (by simpa using ENNReal.ofReal_le_ofReal H.short))
    apply lintegral_mono
    intro a
    exact (row_exact hn H.fraction.1 a hx).le.trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (Real.exp_pos a).le H.fraction.2))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ticks_ae T),
      Measure.quasiMeasurePreserving_snd.ae (round_support n)] with q ht hy
    unfold kernelSum
    simp_rw [fun x => primitive_symm (r*Real.exp q.1) x q.2]
    rw [row_exact hn H.fraction.1 q.1 hy]
    simpa using ENNReal.ofReal_le_ofReal (H.size ht).2

end YauGap.Rough
