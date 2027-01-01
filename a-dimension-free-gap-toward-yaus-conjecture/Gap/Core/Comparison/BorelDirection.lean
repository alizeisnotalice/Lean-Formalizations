module
public import Gap.Core.Comparison.CommonAngle

/-! # Exact directional cost for a bounded Borel heat source -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {l : ℝ} {x : Amb n}

theorem rotate_source (g : TensorRotationGroup n) (x : Amb n) :
    rotateTensor g (stressSource ρ A w) x =
      (ρ*w) ((g : End n) x) • rotateTensor g A x := by
  ext1 v
  change (star g : End n) ((ρ*w) ((g : End n) x) •
    A ((g : End n) x) ((g : End n) v)) = _
  rw [map_smul]
  rfl

theorem source_int (hn : 0 < n) (l : ℝ) (h : SmoothPair ρ A) (hw : Charge w)
    (hx : ‖x‖ = Real.sqrt n) :
    Integrable (fun g => rotateTensor g (stressSource ρ A w) x)
      (tensorHeatLaw n hn l.toNNReal) := by
  obtain ⟨M,hM⟩ := hw.bdd
  have hi := rotation_weight_int hn l h hw.meas hM hx
  have hc := continuous_rotateTensor h.2.1.continuous x
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  simp only [rotate_source]
  exact hi.smul_bdd C hc.aestronglyMeasurable (ae_of_all _ fun g => hC g (mem_univ _))

theorem borel_direction (hn : 0 < n) (l : ℝ) (h : SmoothPair ρ A) (hw : Charge w)
    (hx : ‖x‖ = Real.sqrt n) (a : Amb n) :
    directionCost hn l ρ A w x a =
      ∫ g : TensorRotationGroup n, (ρ*w) ((g : End n) x) *
       ⟪A ((g : End n) x) ((g : End n) a),(g : End n) a⟫_ℝ ∂tensorHeatLaw n hn l.toNNReal := by
  let L := (innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ (Amb n) a)
  rw [directionCost,real_inner_comm]
  change L (∫ g, rotateTensor g (stressSource ρ A w) x ∂tensorHeatLaw n hn l.toNNReal) = _
  rw [← L.integral_comp_comm (source_int hn l h hw hx)]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change ⟪a,rotateTensor g (stressSource ρ A w) x a⟫_ℝ = _
  rw [rotateTensor_pair]
  change ⟪(g : End n) a,(ρ*w) ((g : End n) x) • A ((g : End n) x) ((g : End n) a)⟫_ℝ = _
  rw [real_inner_smul_right,real_inner_comm]

end YauGap.Comparison
