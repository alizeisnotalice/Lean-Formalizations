module
public import Gap.Core.Transfer.Source
public import Gap.Core.Transfer.Angle
public import Gap.Geometry.TensorHeatHilbertSchmidt

/-! # The trace and projected part of the rotated weighted stress -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem normal_symmetric (hn : 0 < n) (h : SmoothPair ρ A) (hw : ContDiff ℝ ∞ w) :
    IsRoundSymmetricTensor (roundChargeTensor ρ A w) := by
  have hb : IsRoundSymmetricTensor (complement A) := by
    have h1 := (smoothPair_roundTensor h).scalarMetric_sub hn
      (show ContDiff ℝ ∞ (fun _ : Amb n => (1:ℝ)) from contDiff_const)
    simp only [one_smul] at h1
    exact h1
  exact hb.smul (h.1.mul hw)

theorem heat_symmetric (hn : 0 < n) (t : NNReal) (hU : IsRoundSymmetricTensor U) :
    IsRoundSymmetricTensor (tensorRotationHeat hn t U) := by
  have he (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (v z : Amb n) :
      ⟪v,U x z⟫_ℝ = ⟪z,U x v⟫_ℝ :=
    (hU.symmetric x hx v z).symm.trans (real_inner_comm _ _)
  have hT := tensorRotationHeat_tangent hn t hU.smooth.continuous
    (fun x hx => ⟨hU.radial x hx,hU.tangent x hx⟩) he
  exact ⟨tensorRotationHeat_contDiff hn t hU.smooth,fun x hx => (hT x hx).2,
    fun x hx => (hT x hx).1,fun x hx v z => (real_inner_comm z _).trans
      (tensorRotationHeat_symmetric hn t hU.smooth.continuous hx he _ _)⟩

theorem heat_trace (hn : 0 < n) (t : NNReal) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
    LinearMap.trace ℝ (Amb n)
        (tensorRotationHeat hn t (roundChargeTensor ρ A w) x).toLinearMap =
      scalarRotationHeat hn t (ρ*w) x := by
  rw [tensorRotationHeat_trace hn t (normal_symmetric hn h hw).smooth.continuous]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  let y := (g : End n) x
  have hy : ‖y‖ = Real.sqrt n := by rw [show y = (g : End n) x from rfl,Unitary.norm_map,hx]
  change LinearMap.trace ℝ (Amb n) ((ρ y*w y) • complement A y).toLinearMap = ρ y*w y
  rw [ContinuousLinearMap.toLinearMap_smul,map_smul,trace_complement hn hy
    (h.2.2.2 y hy).2.1,smul_eq_mul,mul_one]

theorem projected_eq_heat (hn : 0 < n) (t : NNReal) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) :
    projected (tensorRotationHeat hn t (roundChargeTensor ρ A w)) (scalarRotationHeat hn t (ρ*w)) =
      tensorRotationHeat hn t (stressSource ρ A w) := by
  let S := fun x => (ρ*w) x • proj x
  let T := roundChargeTensor ρ A w
  have hs : Continuous S := (h.1.continuous.mul hw.continuous).smul contDiff_proj.continuous
  have ht := (normal_symmetric hn h hw).smooth.continuous
  have hv : Continuous (stressSource ρ A w) := (h.1.continuous.mul hw.continuous).smul h.2.1.continuous
  have he : S = fun y => (1:ℝ) • stressSource ρ A w y + (1:ℝ) • T y := by
    funext y
    simp only [S,T,stressSource,roundChargeTensor,complement,Pi.mul_apply,smul_sub,one_smul]
    abel
  funext x
  rw [projected,sub_eq_iff_eq_add,← tensorRotationHeat_scalar_metric]
  change tensorRotationHeat hn t S x = _
  rw [he,tensorRotationHeat_add_smul hn t hv ht,one_smul,one_smul]

end YauGap.Transfer
