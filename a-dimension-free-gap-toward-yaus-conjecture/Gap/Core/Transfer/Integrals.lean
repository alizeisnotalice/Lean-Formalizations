module
public import Gap.Core.Transfer.MovingDensity

/-! # Integrating a Borel family of kernel observations -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {l : X → ℝ} {x : X → Amb n}
  {q : X → Amb n → ℝ}

theorem moving_observable (h : SmoothPair ρ A) (hl : Measurable l)
    (hx : Measurable x) (hq : Measurable (Function.uncurry q))
    {b : X → Y} (hb : Measurable b) (D : Y → Amb n → ℝ) (hD : Measurable (Function.uncurry D)) :
    Measurable (fun r => ∫ y, kernel n (l r) (x r) y * q r y * D (b r) y ∂weighted ρ) := by
  let _ := h.2.2.1.1
  have hm : Measurable (fun p : X × Amb n => (b p.1,p.2)) :=
    (hb.comp measurable_fst).prodMk measurable_snd
  have hK : Measurable (fun p : X × Amb n => kernel n (l p.1) (x p.1) p.2) :=
    kernel_measurable (hl.comp measurable_fst) (hx.comp measurable_fst) measurable_snd
  have he := (hK.mul hq).mul (hD.comp hm)
  exact (he.stronglyMeasurable.integral_prod_right' (ν := weighted ρ)).measurable

end YauGap.Transfer
