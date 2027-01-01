module

public import Gap.Recovery.ActualTraceDetection
public import Gap.Recovery.PerturbationSectionMultiplier

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection Moving
open scoped ContDiff Topology

variable {n : ℕ}

/-- A smooth Picard step for the genuine positive perturbation equation.
The previous potential supplies the factor of the new charge. -/
theorem smooth_perturbation_picard_step (hn : 0 < n)
    {ρ V v : Amb n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hV : ContDiff ℝ ∞ V) (hv : ContDiff ℝ ∞ v)
    {s l κ q : ℝ} (hs : 0 < s) (hl : 0 < l) (hκ : 0 ≤ κ) (hq : 0 ≤ q) (hSmall : κ*q ≤ 1/2)
    (hρPos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ ρ x)
    (hVPos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hvPos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ v x ∧ v x ≤ 2*q)
    (hPot : ∀ x, ‖x‖ = Real.sqrt n → Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ s*q) :
    ∃ U : Amb n → ℝ, ContDiff ℝ ∞ U ∧
      (∀ x, ‖x‖ = Real.sqrt n → 0 ≤ U x ∧ U x ≤ 2*q) ∧
      (∀ x, ‖x‖ = Real.sqrt n → U x = s⁻¹*Endpoint.roundHeatPrimitive n l
        (fun y => (ρ y*V y)*(1+κ*v y)) x) ∧
      (∀ x, ‖x‖ = Real.sqrt n → -s*lapS U x =
        (ρ x*V x)*(1+κ*v x) - heatApply (kernel n) l (fun y => (ρ y*V y)*(1+κ*v y)) x) := by
  let F := fun y => (ρ y*V y)*(1+κ*v y)
  have hF : ContDiff ℝ ∞ F := (hρ.mul hV).mul (contDiff_const.add (contDiff_const.mul hv))
  obtain ⟨U,hU,hRep,hLap⟩ := smooth_scaled_round_heat_primitive hn hF hs hl
  refine ⟨U,hU,?_,hRep,?_⟩
  · intro x hx
    have hp₁ : ∀ y, ‖y‖ = Real.sqrt n → 0 ≤ F y := by
      intro y hy
      change 0 ≤ (ρ y*V y)*(1+κ*v y)
      exact mul_nonneg (mul_nonneg (hρPos y hy) (hVPos y hy))
        (add_nonneg zero_le_one (mul_nonneg hκ (hvPos y hy).1))
    have hp₂ : ∀ y, ‖y‖ = Real.sqrt n → F y ≤ (2:ℝ) • (ρ*V) y := by
      intro y hy
      have hScale := mul_le_mul_of_nonneg_left (hvPos y hy).2 hκ
      change (ρ y*V y)*(1+κ*v y) ≤ 2*(ρ y*V y)
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hScale,hSmall]) (mul_nonneg (hρPos y hy) (hVPos y hy))
    have hLow := round_heat_primitive_mono hn hl.le continuous_const hF.continuous hp₁ hx
    have hz : Endpoint.roundHeatPrimitive n l (fun _ : Amb n => 0) x = 0 := by
      simp [Endpoint.roundHeatPrimitive,heatApply]
    rw [hz] at hLow
    let G := (2:ℝ) • (ρ*V)
    have hG : Continuous G := (hρ.continuous.mul hV.continuous).const_smul (2:ℝ)
    have hHigh := round_heat_primitive_mono hn hl.le hF.continuous hG hp₂ hx
    change _ ≤ Endpoint.roundHeatPrimitive n l ((2:ℝ) • (ρ*V)) x at hHigh
    rw [round_heat_primitive_smul] at hHigh
    rw [hRep x hx]
    refine ⟨mul_nonneg (inv_nonneg.mpr hs.le) hLow,?_⟩
    rw [inv_mul_eq_div,div_le_iff₀ hs]
    linarith only [hHigh,hPot x hx]
  · intro x hx
    have hh := hLap x hx
    rw [scalarRotationHeat_eq_heatApply hn hl hF.continuous hx] at hh
    change s*lapS U x = _ at hh
    linarith only [hh]

/-- The smooth Picard sequence lies in the uniform positive bounds, and
each next term solves the actual Poisson equation. This supplies smooth
tests without requiring a smooth fixed point for the contracting map. -/
theorem smooth_perturbation_picard_sequence (hn : 0 < n)
    {ρ V : Amb n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hV : ContDiff ℝ ∞ V)
    {s l κ q : ℝ} (hs : 0 < s) (hl : 0 < l) (hκ : 0 ≤ κ) (hq : 0 ≤ q) (hSmall : κ*q ≤ 1/2)
    (hρPos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ ρ x)
    (hVPos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hPot : ∀ x, ‖x‖ = Real.sqrt n → Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ s*q) :
    ∃ U : ℕ → Amb n → ℝ, U 0 = 0 ∧ (∀ i, ContDiff ℝ ∞ (U i)) ∧
      (∀ i x, ‖x‖ = Real.sqrt n → 0 ≤ U i x ∧ U i x ≤ 2*q) ∧
      (∀ i x, ‖x‖ = Real.sqrt n → U (i+1) x = s⁻¹*Endpoint.roundHeatPrimitive n l
        (fun y => (ρ y*V y)*(1+κ*U i y)) x) ∧
      (∀ i x, ‖x‖ = Real.sqrt n → -s*lapS (U (i+1)) x =
        (ρ x*V x)*(1+κ*U i x) - heatApply (kernel n) l (fun y => (ρ y*V y)*(1+κ*U i y)) x) := by
  let D := {v : Amb n → ℝ // ContDiff ℝ ∞ v ∧ ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ v x ∧ v x ≤ 2*q}
  have hStep (v : D) := smooth_perturbation_picard_step hn hρ hV v.2.1 hs hl hκ hq hSmall hρPos hVPos v.2.2 hPot
  let step (v : D) : D := ⟨(hStep v).choose,(hStep v).choose_spec.1,(hStep v).choose_spec.2.1⟩
  let z : D := ⟨0,contDiff_const,fun _ _ => ⟨le_rfl,by positivity⟩⟩
  let W : ℕ → D := fun i => step^[i] z
  let U := fun i => (W i).1
  have hSU (i : ℕ) : U (i+1) = (step (W i)).1 := by
    simp only [U,W,Function.iterate_succ_apply']
  refine ⟨U,rfl,fun i => (W i).2.1,fun i => (W i).2.2,?_,?_⟩
  · intro i x hx
    rw [hSU]
    exact (hStep (W i)).choose_spec.2.2.1 x hx
  · intro i x hx
    rw [hSU]
    exact (hStep (W i)).choose_spec.2.2.2 x hx

end YauGap.Recovery
