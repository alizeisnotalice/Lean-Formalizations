module
public import Gap.Core.Entropy.Dissipation
public import Gap.Endpoint.ActualRoundHeat
public import Gap.Geometry.HeatTraceTimeContinuity

/-! # Positive ambient representatives of a positive heat orbit -/

@[expose] public noncomputable section
open MeasureTheory Metric Filter Set
open scoped ContDiff Topology
namespace YauGap.Entropy
open YauGap.Geometry YauGap.Selection YauGap.Heat YauGap.Endpoint
variable {n : ℕ} {u v : Amb n → ℝ} {x : Amb n} {a t : ℝ}

def shell (n : ℕ) := {x : Amb n | ‖x‖ = Real.sqrt n}

theorem compact_shell (n : ℕ) : IsCompact (shell n) := by
  simpa only [shell,sphere,dist_zero_right] using isCompact_sphere (0 : Amb n) (Real.sqrt n)

theorem positive_floor (hu : Continuous u) (hp : ∀ x ∈ shell n, 0 < u x) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ shell n, a < u x := by
  obtain ⟨x,hx,hm⟩ := (compact_shell n).exists_isMinOn
    (show (shell n).Nonempty from (round_support n).exists) hu.continuousOn
  exact ⟨u x / 2,half_pos (hp x hx),fun _ hy => (half_lt_self (hp x hx)).trans_le (hm hy)⟩

theorem positive_extension {u : Amb n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hp : ∀ x ∈ shell n, 0 < u x) : ∃ g : Amb n → ℝ,
    ContDiff ℝ ∞ g ∧ (∀ z, 0 < g z) ∧ ∀ x ∈ shell n, g =ᶠ[𝓝 x] u := by
  obtain ⟨a,ha,h⟩ := positive_floor hu.continuous hp
  let χ := fun z => Real.smoothTransition (u z / a)
  let g := fun z => χ z * u z + (1-χ z)*a
  have hc : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (hu.div_const a)
  have hid (z : Amb n) (hz : a ≤ u z) : g z = u z := by
    have he : χ z = 1 := Real.smoothTransition.one_of_one_le ((one_le_div ha).2 hz)
    simp [g,he]
  refine ⟨g,(hc.mul hu).add ((contDiff_const.sub hc).mul contDiff_const),?_,?_⟩
  · intro z
    rcases le_or_gt a (u z) with hz|hz
    · rw [hid z hz]
      exact ha.trans_le hz
    rcases le_or_gt (u z) 0 with hh|hh
    · have he : χ z = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hh ha.le)
      simpa [g,he] using ha
    have hχ : χ z < 1 := Real.smoothTransition.lt_one_of_lt_one ((div_lt_one ha).mpr hz)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.smoothTransition.nonneg _) hh.le)
      (mul_pos (sub_pos.mpr hχ) ha)
  · intro z hz
    filter_upwards [hu.continuous.continuousAt.eventually (lt_mem_nhds (h z hz))] with y hy
    exact hid y hy.le

theorem grad_local (h : u =ᶠ[𝓝 x] v) : gradS u =ᶠ[𝓝 x] gradS v :=
  h.gradient.mono fun y hy => congrArg (proj y) hy

theorem lap_local (h : u =ᶠ[𝓝 x] v) : lapS u x = lapS v x := by
  unfold lapS divS covD
  rw [(grad_local h).fderiv_eq]

theorem restricted_dissipation (hn : 0 < n) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ z ∈ shell n, 0 < u z) (hv : ContDiff ℝ ∞ v)
    (he : ∀ x ∈ shell n, v x = lapS u x) :
    2*fisherPair u v ≤ heatLoss u v := by
  obtain ⟨g,hg,hp',hh⟩ := positive_extension hu hp
  have ha : ∀ᵐ z ∂round n, g z = u z :=
    (round_support n).mono fun z hz => (hh z hz).eq_of_nhds
  have hJ : fisherPair g v = fisherPair u v := by
    unfold fisherPair
    congr 1
    apply integral_congr_ae
    filter_upwards [ha] with z hz
    rw [hz]
  have hD : heatLoss g v = heatLoss u v := by
    apply integral_congr_ae
    filter_upwards [ha] with z hz
    rw [hz]
  rw [← hJ,← hD]
  exact fisher_dissipation hn hg hp' hv (fun z hz => (he z hz).trans (lap_local (hh z hz)).symm)

end YauGap.Entropy
