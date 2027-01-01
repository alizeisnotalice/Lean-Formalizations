module
public import Gap.Core.Transfer.Measurable

/-! # Measurability of the rotation densities with Borel input -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat
variable {X : Type*} [MeasurableSpace X] {l : X → ℝ} {x a : X → Amb n}
  {q : X → Amb n → ℝ}

theorem moving_ρq (h : SmoothPair ρ A) (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (fun r => ρ*q r)) :=
  (h.1.continuous.measurable.comp measurable_snd).mul hq

theorem moving_angle (hn : 0 < n) (h : SmoothPair ρ A) (hl : Measurable l)
    (hx : Measurable x) (hq : Measurable (Function.uncurry q)) :
    Measurable (fun r => heatAngle hn (l r) ρ A (q r) (x r)) := by
  have hC := (Geometry.tensorCoordinates (n := n)).continuous_of_finiteDimensional.measurable
  have hB := (continuous_complement h.2.1.continuous).measurable
  have hV : Measurable (Function.uncurry (fun r => roundChargeTensor ρ A (q r))) :=
    (moving_ρq h hq).smul (hB.comp measurable_snd)
  exact (moving_scalar hn hl hx (moving_ρq h hq)).sub
    ((hC.comp (hB.comp hx)).inner (hC.comp (moving_tensor hn hl hx hV)))

theorem moving_direction (hn : 0 < n) (h : SmoothPair ρ A) (hl : Measurable l)
    (hx : Measurable x) (ha : Measurable a) (hq : Measurable (Function.uncurry q)) :
    Measurable (fun r => directionCost hn (l r) ρ A (q r) (x r) (a r)) := by
  have hV : Measurable (Function.uncurry (fun r => stressSource ρ A (q r))) :=
    (moving_ρq h hq).smul (h.2.1.continuous.measurable.comp measurable_snd)
  have hev : Continuous (fun p : End n × Amb n => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hev.measurable.comp ((moving_tensor hn hl hx hV).prodMk ha)).inner ha

end YauGap.Transfer
