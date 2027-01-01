module
public import Gap.Core.Rough.Limit
public import Gap.Core.Rough.Potential
public import Gap.Core.Components.Identification
public import Gap.Endpoint.WeakRoundChain

/-! # The first coordinate of the Sobolev graph agrees with the Schur transform -/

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

theorem regular_primitive (hn : 0 < n) (hr : 0 < r) (hm : Measurable F)
    (a : ℝ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Ufield hn r F a x = Transport.integrateHeat (r*Real.exp a) (round n) (slice F a) x := by
  have hg : Measurable (slice F a) := hm.comp (measurable_const.prodMk measurable_id)
  have he := Components.primitive_eq hn (isotropic_round_smoothPair hn)
    (mul_pos hr (Real.exp_pos a)).le hg hx
  rw [weighted_one_eq_round,show (fun _ : Amb n => (1:ℝ)) * slice F a = slice F a from
    one_mul _] at he
  exact he

theorem times_product (H : Window V T r) (hF : Regular V B T F)
    (hi : Integrable (fun a => scalarFirstEnergy (r*Real.exp a) (Ufield hn r F a)) (ticks T)) :
    Integrable (Function.uncurry (Ufield hn r F)) (law T n) := by
  have hL₀ (a : ℝ) : 0 < r*Real.exp a := mul_pos H.fraction.1 (Real.exp_pos _)
  have hm : Measurable (Function.uncurry (Ufield hn r F)) :=
    primitive_measurable hn (F := slice F) (measurable_const.mul Real.measurable_exp)
      (fun a => (hL₀ a).le) hF.meas
  have hE : Integrable (fun a => Real.exp a) (ticks T) :=
    (time_integrable H.pos _).mp (time_id H.pos)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun a => round_integrable_of_continuous
    (hF.u_smooth H.fraction.1 a).continuous,?_⟩
  apply (hi.add (hE.const_mul r)).mono'
    (hm.stronglyMeasurable.norm.integral_prod_right' (ν := round n)).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact mass_first (hF.u_smooth H.fraction.1 a) (hL₀ a)

theorem Output.value_eq (H : Window V T r) (hF : Regular V B T F) (hJ : Output hn r T F J)
    (hi : Integrable (fun a => scalarFirstEnergy (r*Real.exp a) (Ufield hn r F a)) (ticks T)) :
    value J =ᵐ[round n] potential T r F := by
  have h := weak_value (times_product H hF hi) hJ.eq
  filter_upwards [h,potential_eq hn H hF.meas hF.square,round_support n] with x hx he hy
  rw [hx,he.2]
  exact integral_congr_ae (ae_of_all _ fun a => regular_primitive hn H.fraction.1 hF.meas a hy)

end YauGap.Rough
