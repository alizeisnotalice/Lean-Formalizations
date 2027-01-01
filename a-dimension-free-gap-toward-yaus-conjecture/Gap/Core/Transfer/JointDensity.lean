module
public import Gap.Core.Transfer.MovingWedge

/-! # Borel representative for the entire marked pair law -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {X : Type*} [MeasurableSpace X] {l : X → ℝ}
  {q v : X → Amb n → ℝ}

def jointDensity (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (s l : ℝ) (w F : Amb n → ℝ) :=
  heatProjection hn l ρ A w F + s⁻¹ *
    (heatNormal hn l ρ A w F +
      (∫ x, F x^2 * normalCost n l ρ A w x ∂weighted ρ)) +
    ∫ x, wedgeDensity n l ρ A w x (gradS F x) ∂round n

theorem joint_eq (hn : 0 < n) (h : SmoothPair ρ A) {l : ℝ} (hl : 0 < l)
    (hF : Continuous F) (hF0 : Bounded H F) (hw : Continuous w) (hb : Bounded M w) :
    jointTransfer hn ρ A s l w F = jointDensity hn ρ A s l w F := by
  unfold jointTransfer jointDensity
  rw [← heatNormal_eq hn h hl hF.measurable hF0 hw.measurable hb,
    ← round_normal_trace_angle_kernel_eq_angularIHat hn h hl
      (F := fun x => F x^2) (hF.pow 2) hw]
  refine congrArg₂ (· + ·) rfl ?_
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  exact wedgeCost_eq hn hx (proj_tangent hn hx _)

theorem joint_measurable (hn : 0 < n) (h : SmoothPair ρ A) (hl : Measurable l)
    (hq : Measurable (Function.uncurry q)) (hv : Measurable (Function.uncurry v))
    (hd : Measurable (Function.uncurry (fun r => gradS (v r)))) :
    Measurable (fun r => jointDensity hn ρ A s (l r) (q r) (v r)) := by
  let _ := h.2.2.1.1
  let Y := X × Amb n
  have hl' : Measurable (fun p : Y => l p.1) := hl.comp measurable_fst
  have hs : Measurable (fun p : Y => p.2) := measurable_snd
  have hq' : Measurable (Function.uncurry (fun p : Y => q p.1)) :=
    hq.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hP := (moving_direction hn h hl' hs hd hq').stronglyMeasurable
  have hN := ((hv.pow_const 2).mul (moving_angle hn h hl' hs hq')).stronglyMeasurable
  have hJ := ((hv.pow_const 2).mul (moving_normal h hl' hs hq')).stronglyMeasurable
  have hV := (moving_wedge h hl' hs hd hq').stronglyMeasurable
  have hω := (isotropic_round_stress hn).1
  exact (((hP.integral_prod_right' (ν := round n)).measurable.add
    (measurable_const.mul ((hN.integral_prod_right' (ν := weighted ρ)).measurable.add
      (hJ.integral_prod_right' (ν := weighted ρ)).measurable))).add
        (hV.integral_prod_right' (ν := round n)).measurable)

end YauGap.Transfer
