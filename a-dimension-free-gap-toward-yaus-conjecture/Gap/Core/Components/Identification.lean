module
public import Gap.Core.Components.TimeMass
public import Gap.Core.Components.Value
public import Gap.Core.Components.Kernel
public import Gap.Core.Transport.SobolevSum

/-! # The summed first jet represents the time integral of the physical heat kernel -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Endpoint YauGap.Comparison

theorem summed_value (hn : 0 < n) (h : SmoothPair ρ A) {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    {g : ℝ → Amb n → ℝ} (hm : Measurable (Function.uncurry g))
    (hg : ∀ t ∈ Ioc 0 T, ContDiff ℝ ∞ (ρ*g t)) (J : JetLp n) :
    let U t := primitive hn (r*t) (ρ*g t)
    Integrable (fun t => scalarFirstEnergy (r*t) (U t)) (logTime T) →
    (∀ W : JetLp n, ⟪J,W⟫_ℝ =
      ∫ t,∫ x,⟪valueJet (U t) x,W x⟫_ℝ ∂round n ∂logTime T) →
    (∀ᵐ x ∂round n, Integrable (fun t => Transport.integrateHeat (r*t) (weighted ρ) (g t) x)
      (logTime T)) ∧
    value J =ᵐ[round n] (fun x =>
       ∫ t, Transport.integrateHeat (r*t) (weighted ρ) (g t) x ∂logTime T) := by
  intro U hI hJ
  let L (t : ℝ) := r*max t 0
  let V (t : ℝ) := primitive hn (L t) (ρ*g t)
  have hL (t : ℝ) : 0 ≤ L t := mul_nonneg hr.le (le_max_right _ _)
  have hV (t : ℝ) (ht : t ∈ Ioc 0 T) : V t = U t := by
    dsimp only [V,U,L]
    rw [max_eq_left ht.1.le]
  have hm' : Measurable (Function.uncurry V) := primitive_measurable hn (F := fun t => ρ*g t) (L := L)
    (measurable_const.mul (measurable_id.max measurable_const)) hL
    ((h.1.continuous.measurable.comp measurable_snd).mul hm)
  have hi : Integrable (Function.uncurry V) ((logTime T).prod (round n)) :=
    integrable_values hT hr (fun t ht => primitive_smooth hn (hL t) (hg t ht)) hm'
      (hI.congr ((ae_time T).mono fun t ht => congrArg (scalarFirstEnergy (r*t)) (hV t ht).symm))
  have hval : value J =ᵐ[round n] (fun x => ∫ t, V t x ∂logTime T) := by
    apply weak_value hi
    intro W
    rw [hJ W]
    apply integral_congr_ae
    filter_upwards [ae_time T] with t ht
    rw [hV t ht]
  have he (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (fun t => V t x) =ᵐ[logTime T] (fun t => Transport.integrateHeat (r*t) (weighted ρ) (g t) x) :=
    (ae_time T).mono fun t ht => by
      have hg' : Measurable (g t) := hm.comp (measurable_const.prodMk measurable_id)
      change V t x = _
      rw [hV t ht]
      exact primitive_eq hn h (mul_pos hr ht.1).le hg' hx
  exact ⟨(hi.prod_left_ae.and (round_support n)).mono fun x hx => hx.1.congr (he x hx.2),
    hval.trans ((round_support n).mono fun x hx => integral_congr_ae (he x hx))⟩

end YauGap.Components
