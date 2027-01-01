module
public import Gap.Core.Rough.Output

/-! # Bounded summation and all fixed probes on the regular domain -/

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

theorem Regular.test_integrable (hB : 0 ≤ B) (H : Window V T r)
    (hF : Regular V B T F) (W : JetLp n) : Integrable (test hn r F W) (ticks T) := by
  obtain ⟨C,hC,hV⟩ := Components.summed_volume hB
  let L (a : ℝ) := r*Real.exp a
  let U := Ufield hn r F
  let Z (a : ℝ) := valueJet (U a)
  have hL : Measurable L := measurable_const.mul Real.measurable_exp
  have hL₀ (a : ℝ) : 0 ≤ L a := (mul_pos H.fraction.1 (Real.exp_pos a)).le
  have hU : Measurable (Function.uncurry U) :=
    Components.primitive_measurable hn (F := slice F) hL hL₀ hF.meas
  have hu (a : ℝ) : ContDiff ℝ ∞ (U a) := hF.u_smooth H.fraction.1 a
  have hZ : StronglyMeasurable (Function.uncurry Z) := valueJet_measurable hU hu
  have hi (a : ℝ) : Integrable (fun x => ‖Z a x‖^2) (round n) :=
    round_integrable_of_continuous ((valueJet_cont (hu a)).norm.pow 2)
  have hb := hV n hn V T H.pos H.short r H.fraction.1 H.fraction.2 H.limit
    (slice F) hF.smooth hF.support (fun a => lTwo (slice F a)) (lTwo_integrable hF.square)
    (fun _ ha => H.basic hF ha) Z hZ hi (fun _ _ _ => (valueJet_sq _ _).le)
  let w := (Lp.aestronglyMeasurable W).mk W
  have hw : StronglyMeasurable w := (Lp.aestronglyMeasurable W).stronglyMeasurable_mk
  have he : ⇑W =ᵐ[round n] w := (Lp.aestronglyMeasurable W).ae_eq_mk
  have hw₂ : MemLp w 2 (round n) := (memLp_congr_ae he).mp (Lp.memLp W)
  apply (hb w hw (hw₂.integrable_norm_pow (by norm_num))).1.congr
  filter_upwards with a
  exact integral_congr_ae (he.symm.mono fun x hx => congrArg (fun z => ⟪Z a x,z⟫_ℝ) hx)

theorem output_exists (hn : 0 < n) (hB : 0 ≤ B) (H : Window V T r) (hF : Regular V B T F) :
    ∃ J, Output hn r T F J ∧
      Integrable (fun a => scalarFirstEnergy (r*Real.exp a) (Ufield hn r F a)) (ticks T) := by
  obtain ⟨_,_,hV⟩ := M15_scalar hB
  obtain ⟨hi,_,J,hJ,_,he⟩ := hV n hn V T H.pos H.short r H.fraction.1 H.fraction.2 H.limit
    (slice F) hF.smooth hF.meas hF.support (fun a => lTwo (slice F a)) (lTwo_integrable hF.square)
    (fun _ ha => H.basic hF ha)
  exact ⟨J,⟨hJ,hF.test_integrable hB H,he⟩,hi⟩

end YauGap.Rough
