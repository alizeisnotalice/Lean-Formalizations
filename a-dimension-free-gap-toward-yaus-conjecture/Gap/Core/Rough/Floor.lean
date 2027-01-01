module
public import Gap.Core.Components.Physical

/-! # Logarithmic unit steps of a moving level -/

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
variable {B T r t : ℝ} {V : MovingHeatLevel n}

def ticks (T : ℝ) := volume.restrict {a : ℝ | Real.exp a ≤ T}
def step (a : ℝ) := Real.exp (⌊a⌋ : ℤ)

theorem ticks_ae (T : ℝ) : ∀ᵐ a ∂ticks T, Real.exp a ≤ T :=
  ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const)

theorem step_pos (a : ℝ) : 0 < step a := Real.exp_pos _
theorem step_le (a : ℝ) : step a ≤ Real.exp a := Real.exp_le_exp.mpr (Int.floor_le a)

theorem drift (V : MovingHeatLevel n) (hT : 2*T ≤ V.limit)
    {a : ℝ} (ha : Real.exp a ≤ T) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    |V.level (Real.exp a) x - V.level (step a) x| ≤ 96 := by
  have hTU := (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans hT
  have hl : Real.log (Real.exp a / step a) ≤ 1 := by
    rw [Real.log_div (Real.exp_pos _).ne' (step_pos _).ne', step,Real.log_exp,Real.log_exp]
    linarith only [Int.lt_floor_add_one a]
  obtain ⟨h₁,h₂⟩ := V.drift _ (step_pos a) _ (step_le a) hTU x hx
  exact abs_le.mpr ⟨by linarith only [hl,h₁],by linarith only [hl,h₂]⟩

end YauGap.Rough
