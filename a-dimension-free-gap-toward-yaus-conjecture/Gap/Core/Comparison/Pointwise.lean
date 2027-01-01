module
public import Gap.Core.Comparison.Transport

/-! # Normal-line averages at fixed endpoints of a heat rotation -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open InnerProductSpace
variable {I : Type*} [Fintype I] {x y : Amb n}

theorem exterior_avg (p : I → ℝ) (ν : I → Amb n) (hp : ∑ i, p i = 1)
    (hB : ∑ i, p i • rankOne ℝ (ν i) (ν i) = complement A x) (y : Amb n) :
    roundNormalTraceAngle n A x y =
      ∑ i, p i * projectedLineGap n A (sphereBivector n x (ν i)) y := by
  rw [roundNormalTraceAngle,bivectorTensor_of_normalLaw _ _ _ p ν hB]
  simp only [projectedLineGap,lineMoment,mul_sub,mul_one,Finset.sum_sub_distrib,hp]
  congr 1
  let T := bivectorTensor (Heat.basis n) ((Real.sqrt (n:ℝ))⁻¹ • y) (complement A y)
  let e (i) := sphereBivector n x (ν i)
  change ⟪∑ i, p i • lineTensor (e i),T⟫_ℝ = ∑ i, p i * ⟪lineTensor (e i),T⟫_ℝ
  rw [sum_inner (𝕜 := ℝ) Finset.univ (fun i => p i • lineTensor (e i)) T]
  exact Finset.sum_congr rfl fun i _ => real_inner_smul_left (lineTensor (e i)) T (p i)

theorem rotated_line (h : SmoothPair ρ A) (hx : ‖x‖ = Real.sqrt n)
    {v : Amb n} (hv : ‖v‖ = 1) (hxv : ⟪x,v⟫_ℝ = 0) (g : TensorRotationGroup n) :
    ⟪A ((g : End n) x) ((g : End n) v),(g : End n) v⟫_ℝ =
      1 - ⟪Geometry.tensorCoordinates (rankOne ℝ v v),
        Geometry.tensorCoordinates (rotateTensor g (complement A) x)⟫_ℝ := by
  let R := Unitary.linearIsometryEquiv g
  have hy : ‖R x‖ = Real.sqrt n := (R.norm_map x).trans hx
  have hT := rotateTensor_symmetric g (V := complement A) (x := x)
    (complement_symmetric (h.2.2.2 (R x) hy).2.1)
  change ⟪A (R x) (R v),R v⟫_ℝ = 1 -
    ⟪Geometry.tensorCoordinates ((innerSL ℝ v).smulRight v),
      Geometry.tensorCoordinates (rotateTensor g (complement A) x)⟫_ℝ
  rw [pair_round_rankOne _ _ _ hT,rotateTensor_pair]
  change _ = 1 - ⟪R v,proj (R x) (R v) - A (R x) (R v)⟫_ℝ
  have hp : ⟪R v,R x⟫_ℝ = 0 := (real_inner_comm _ _).trans ((R.inner_map_map x v).trans hxv)
  rw [proj_eq_self_of_tangent hp,inner_sub_right,real_inner_self_eq_norm_sq,R.norm_map,hv,
    one_pow,sub_sub_cancel,real_inner_comm]

theorem tangent_avg (h : SmoothPair ρ A) (hx : ‖x‖ = Real.sqrt n)
    (p : I → ℝ) (ν : I → Amb n) (hp : ∑ i, p i = 1)
    (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪x,ν i⟫_ℝ = 0)
    (hB : ∑ i, p i • rankOne ℝ (ν i) (ν i) = complement A x) (g : TensorRotationGroup n) :
    tangentLoss A x g =
      ∑ i, p i * ⟪A ((g : End n) x) ((g : End n) (ν i)),(g : End n) (ν i)⟫_ℝ := by
  simp_rw [fun i => rotated_line h hx (hν i).1 (hν i).2 g,mul_sub,mul_one,
    Finset.sum_sub_distrib,hp]
  rw [tangentLoss,← hB,map_sum,sum_inner]
  simp only [map_smul,real_inner_smul_left]

end YauGap.Comparison
