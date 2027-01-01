module
public import Gap.Core.Transfer.Marker

/-! # Maximum principle without ellipticity constants -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem physical_abs_le (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (P : RoundDensityBounds ρ) (v : Lp ℝ 2 (weighted ρ))
    (hv : ∀ᵐ x ∂weighted ρ, |v x| ≤ M) :
    ∀ᵐ x ∂weighted ρ, |weightedPhysicalResolvent hn P h.1.continuous hs v x| ≤ M := by
  let _ := h.2.2.1.1
  let c := Lp.const 2 (weighted ρ) M
  have hc : c =ᵐ[weighted ρ] fun _ => M := Lp.coeFn_const _ _ _
  have ha : ∀ᵐ x ∂weighted ρ, absoluteWeighted v x ≤ c x := by
    filter_upwards [hv,hc,absoluteWeighted_ae v] with x hx hy hz
    rwa [hz,hy]
  have hm := weightedPhysicalResolvent_mono_ae hn P h hs ha
  rw [weightedPhysicalResolvent_eq_obstacle hn P h hs c,obstacleValueResolvent_const] at hm
  filter_upwards [weightedPhysicalResolvent_abs_le hn P h hs v,hm,hc] with x hx hy hz
  exact (hx.trans hy).trans hz.le

theorem Marker.abs_le (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hm : Marker ρ s F G) (hG : ∀ x, ‖x‖ = Real.sqrt n → |G x| ≤ M) :
    ∀ x, ‖x‖ = Real.sqrt n → |F x| ≤ M := by
  obtain ⟨P⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
  have he := (smooth_resolvent_iff hn h P hs ⟨F,hm.smooth⟩ ⟨G,hm.source⟩).mpr
    ((Mixed.charge_iff h).mp hm.eqn)
  have hF : smoothValue P ⟨F,hm.smooth⟩ =ᵐ[weighted ρ] F := weightedH2Value_smooth_ae P hm.smooth
  have hg : smoothValue P ⟨G,hm.source⟩ =ᵐ[weighted ρ] G := weightedH2Value_smooth_ae P hm.source
  have hv : ∀ᵐ x ∂weighted ρ, |smoothValue P ⟨G,hm.source⟩ x| ≤ M := by
    filter_upwards [hg,h.2.2.1.2.1] with x hx hy
    rw [hx]
    exact hG x hy
  have hb := physical_abs_le hn h hs P _ hv
  rw [← he] at hb
  have ha : (fun x => max |F x| M) =ᵐ[weighted ρ] fun _ => M := by
    filter_upwards [hF,hb] with x hx hy
    rw [hx] at hy
    exact max_eq_right hy
  have hr := (Measure.absolutelyContinuous_of_le_smul P.le_weighted) ha
  intro x hx
  exact max_eq_right_iff.mp (round_eq_on_sphere_of_ae hn
    (hm.smooth.continuous.abs.max continuous_const) continuous_const hr hx)

end YauGap.Transfer
