module

public import Gap.Selection.CovariantHeatJetNorm
public import Gap.Core.RankOne.Tangent
public import Gap.Angular.TensorColumnEnergy

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

def tensorTangentSandwich (x : Amb n) : End n →L[ℝ] End n :=
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  (C (proj x)).comp (C.flip (proj x))

theorem tensorTangentSandwich_apply (x : Amb n) (T : End n) (v : Amb n) :
    tensorTangentSandwich x T v = proj x (T (proj x v)) := rfl

def tensorTangentProject (V : Amb n → End n) (x : Amb n) : End n :=
  tensorTangentSandwich x (V x)

theorem tensorTangentProject_smooth {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (tensorTangentProject V) :=
  contDiff_proj.clm_comp (hV.clm_comp contDiff_proj)

theorem tensorTangentProject_tangent (hn : 0 < n) (V : Amb n → End n) :
    TangentRoundTensor (tensorTangentProject V) := by
  intro x hx
  constructor
  · rw [tensorTangentProject,tensorTangentSandwich_apply,proj_apply_radial_zero hn hx,map_zero,map_zero]
  · intro a
    exact proj_tangent hn hx (V x (proj x a))

theorem tensorTangentProject_eq_on {V : Amb n → End n} (hV : TangentRoundTensor V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : tensorTangentProject V x = V x :=
  tangentRoundTensor_proj hV hx

theorem hsSq_mul_proj_left_le (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (T : End n) : hsSq (proj x*T) ≤ hsSq T := by
  rw [hsSq_eq_sum_columns,hsSq_eq_sum_columns]
  exact Finset.sum_le_sum (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (RankOne.project_le hn hx _) 2)

theorem proj_adjoint_self (x : Amb n) : (proj x).adjoint = proj x := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,proj_inner_swap]

theorem hsSq_mul_proj_right_le (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (T : End n) : hsSq (T*proj x) ≤ hsSq T := by
  have h := hsSq_mul_proj_left_le hn hx T.adjoint
  have hAdj : (T*proj x).adjoint = (proj x).adjoint*T.adjoint :=
    ContinuousLinearMap.adjoint_comp T (proj x)
  rw [← proj_adjoint_self x,← hAdj,hsSq_adjoint,hsSq_adjoint] at h
  exact h

theorem tensorTangentSandwich_hsSq_le (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (T : End n) : hsSq (tensorTangentSandwich x T) ≤ hsSq T :=
  (hsSq_mul_proj_left_le hn hx (T*proj x)).trans (hsSq_mul_proj_right_le hn hx T)

theorem tensorTangentProject_rotate (g : TensorRotationGroup n) (V : Amb n → End n)
    (x : Amb n) : rotateTensor g (tensorTangentProject V) x =
      tensorTangentSandwich x (rotateTensor g V x) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [rotateTensor_apply,tensorTangentSandwich_apply,rotateTensor_apply,
    tensorTangentProject,tensorTangentSandwich_apply,proj_rotate]
  let G := Unitary.linearIsometryEquiv g
  let w := V (G x) (G (proj x u))
  have h := proj_rotate (star g) (G x) w
  change proj (G.symm (G x)) (G.symm w) = G.symm (proj (G x) w) at h
  rw [G.symm_apply_apply] at h
  exact h.symm

theorem tensorTangentProject_lie {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    (a b x : Amb n) :
    tensorLieDerivative (planeKilling a b) (tensorTangentProject V) x =
      tensorTangentSandwich x (tensorLieDerivative (planeKilling a b) V x) := by
  have h₁ := coordinateRotation_tensor_derivative_zero a b x (tensorTangentProject_smooth hV)
  have h₂ := (tensorTangentSandwich x).hasFDerivAt.comp_hasDerivAt 0
    (coordinateRotation_tensor_derivative_zero a b x hV)
  have hEq : (fun t => rotateTensor (coordinateRotation a b t) (tensorTangentProject V) x) =
      (fun t => tensorTangentSandwich x (rotateTensor (coordinateRotation a b t) V x)) :=
    funext (fun t => tensorTangentProject_rotate (coordinateRotation a b t) V x)
  rw [hEq] at h₁
  exact h₁.unique h₂

theorem tensorTangentProject_jet_contract (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖rotationTensorJet (tensorTangentProject V) x‖^2 ≤ ‖rotationTensorJet V x‖^2 := by
  rw [rotationTensorJet_normSq,rotationTensorJet_normSq,tensorLieEnergy,tensorLieEnergy]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [tensorTangentProject_lie hV]
  exact tensorTangentSandwich_hsSq_le hn hx _

theorem tensorTangentProject_scaledJet_contract (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) {t : ℝ} (ht : 0 ≤ t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (χ : Amb n → ℝ) :
    ‖tensorScaledCutJet t χ (tensorTangentProject V) x‖^2 ≤ ‖tensorScaledCutJet t χ V x‖^2 := by
  rw [tensorScaledCutJet_normSq ht,tensorScaledCutJet_normSq ht,← hsSq,← hsSq]
  exact mul_le_mul_of_nonneg_left (add_le_add (tensorTangentProject_jet_contract hn hV hx)
    (mul_le_mul_of_nonneg_left (tensorTangentSandwich_hsSq_le hn hx (V x))
      (inv_nonneg.mpr ht))) (sq_nonneg _)

end YauGap.Selection
