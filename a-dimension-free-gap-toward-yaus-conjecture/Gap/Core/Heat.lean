module
public import Gap.Core.Heat.Initial
public import Gap.Recovery.RoundKernelDifferentiation
public import Gap.Recovery.RoundHeatSemigroup

/-! # Construction of the round heat kernel for every positive dimension parameter -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery

variable {n : ℕ} {x : Amb n} {t : ℝ} {f : Amb n → ℝ}

theorem flow_lap (hn : 0 < n) (ht : 0 < t) (hf : Continuous f) (hx : ‖x‖ = Real.sqrt n) :
    lapS (heatApply (kernel n) t f) x = flow 1 (round n) f t x := by
  have he : heatApply (kernel n) t f = fun z => ∫ y, f y • kernel n t z y ∂round n := by
    funext z
    rw [heatApply, ite_eq_right ht.ne']
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have hk : ContDiff ℝ ∞ (Function.uncurry (kernel n t)) := kernel_smooth hn ht
  rw [he, roundLap_weighted_integral hk ((isotropic_round_stress hn).integrable hf),flow]
  apply integral_congr_ae
  filter_upwards [round_support n] with y hy
  have hs : (fun z => kernel n t z y) = profile n t ∘ coord y :=
    funext (fun z => kernel_symm _ _ _)
  rw [hs,profile_equation hn hy hx ht, coord_comm y x, smul_eq_mul,mul_comm]

theorem heat_solves (hn : 0 < n) (hf : ContDiff ℝ ∞ f) :
    SolvesRoundHeat f (fun t => heatApply (kernel n) t f) := by
  refine ⟨heat_continuous hn hf, ?_, ?_, ?_⟩
  · intro t ht
    simp only [heatApply_eq ht]
    exact flow_smooth hn 0 ht hf
  · intro x _
    simp [heatApply]
  · intro t ht x hx
    rw [flow_lap hn ht hf.continuous hx]
    apply (flow_deriv hn (isotropic_round_stress hn) ht hf.continuous hx).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with r hr
    exact congrFun (heatApply_eq hr f) x

theorem actual_heat_kernel (hn : 0 < n) : IsRoundHeatKernel (kernel n) := by
  exact ⟨fun _ ht => kernel_smooth hn ht,
    fun t ht x y hx hy => ⟨kernel_positive hn ht hx hy,kernel_symm t x y⟩,
    fun _ ht _ hx => kernel_mass hn ht hx, fun _ hf => heat_solves hn hf⟩

theorem joint_laplacian (hn : 0 < n) : RoundHeatJointLaplacian (kernel n) := by
  intro f hf
  have hg : ContinuousOn (fun p : ℝ × Amb n => flow 1 (round n) f p.1 p.2)
      (Ioi (0:ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n}) := by
    rintro ⟨t,x⟩ h
    exact (flow_continuousAt hn 1 h.1 hf.continuous x).continuousWithinAt
  exact hg.congr (fun _ h => flow_lap hn h.1 hf.continuous h.2)

end YauGap.Heat
