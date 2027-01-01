module

public import Gap.Geometry.TensorHeatInfinitesimal

/-! # Horizontal infinitesimal rotation and the intrinsic tensor connection -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace NormedSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

/-- Both endomorphism slots represent tangent directions on the given sphere. -/
def TangentRoundTensor (V : Amb n → End n) : Prop :=
  ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → V x x = 0 ∧ ∀ y, ⟪V x y,x⟫_ℝ = 0

theorem tensorLieDerivative_contDiff (K : End n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (tensorLieDerivative K V) :=
  (((hV.fderiv_right (by simp)).clm_apply K.contDiff).add
    (hV.mul contDiff_const)).sub (contDiff_const.mul hV)

theorem covDTensor_contDiff {V : Amb n → End n} {Y : Amb n → Amb n}
    (hV : ContDiff ℝ ∞ V) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun x => covDTensor V x (Y x)) := by
  have hD := (hV.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply (contDiff_proj.clm_apply hY)
  exact (contDiff_proj.mul hD).mul contDiff_proj

theorem covDTensor_contDiff_joint {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun p : Amb n × Amb n => covDTensor V p.1 p.2) := by
  have hP := contDiff_proj.comp (contDiff_fst (E := Amb n) (F := Amb n))
  have hD := ((hV.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).comp contDiff_fst).clm_apply
    (hP.clm_apply contDiff_snd)
  exact (hP.mul hD).mul hP

theorem tensorLieDerivative_tangent_planar (a b : Amb n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V) :
    TangentRoundTensor (tensorLieDerivative (planeKilling a b) V) := by
  intro x hx
  let g := fun t => coordinateRotation a b t
  let D := tensorLieDerivative (planeKilling a b) V x
  have hD : HasDerivAt (fun t => rotateTensor (g t) V x) D 0 :=
    coordinateRotation_tensor_derivative_zero a b x hV
  refine ⟨?_, ?_⟩
  · let E := ContinuousLinearMap.apply ℝ (Amb n) x
    have h := E.hasFDerivAt.comp_hasDerivAt 0 hD
    have hEq : (fun t => E (rotateTensor (g t) V x)) = fun _ => (0 : Amb n) := by
      funext t
      change rotateTensor (g t) V x x = 0
      rw [rotateTensor_apply, (hTan _ ((Unitary.norm_map (g t) x).trans hx)).1, map_zero]
    change HasDerivAt (fun t => E (rotateTensor (g t) V x)) (D x) 0 at h
    rw [hEq] at h
    exact h.unique (hasDerivAt_const 0 0)
  · intro y
    let E := (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ (Amb n) y)
    have h := E.hasFDerivAt.comp_hasDerivAt 0 hD
    have hEq : (fun t => E (rotateTensor (g t) V x)) = fun _ => (0 : ℝ) := by
      funext t
      change ⟪x,rotateTensor (g t) V x y⟫_ℝ = 0
      rw [rotateTensor_pair, real_inner_comm ((V ((g t : End n) x)) ((g t : End n) y))
        ((g t : End n) x)]
      exact (hTan _ ((Unitary.norm_map (g t) x).trans hx)).2 _
    change HasDerivAt (fun t => E (rotateTensor (g t) V x)) ⟪x,D y⟫_ℝ 0 at h
    rw [hEq] at h
    exact (real_inner_comm x (D y)).trans (h.unique (hasDerivAt_const 0 0))

theorem tangentRoundTensor_proj {V : Amb n → End n} (hV : TangentRoundTensor V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    (proj x).comp ((V x).comp (proj x)) = V x := by
  have hT := hV x hx
  rw [comp_proj_of_annihilates hT.1]
  apply ContinuousLinearMap.ext
  intro y
  change proj x (V x y) = V x y
  rw [proj_apply, real_inner_comm (V x y) x, hT.2, zero_smul, smul_zero, sub_zero]

/-- Horizontal projection at x of the infinitesimal action for an arbitrary
skew endomorphism whose stabilizer component at x vanishes. -/
theorem tensorLieDerivative_proj_of_horizontal
    {x : Amb n} {K : End n} (V : Amb n → End n) (hVrad : V x x = 0)
    (hVtan : ∀ y, ⟪V x y,x⟫_ℝ = 0)
    (hKtan : ⟪K x,x⟫_ℝ = 0) (hKhor : ∀ y, proj x (K (proj x y)) = 0) :
    (proj x).comp ((tensorLieDerivative K V x).comp (proj x)) = covDTensor V x (K x) := by
  let P := proj x
  have hKx : P (K x) = K x := by
    change proj x (K x) = K x
    rw [proj_apply, real_inner_comm (K x) x, hKtan, zero_smul, smul_zero, sub_zero]
  have hright : (V x).comp P = V x := comp_proj_of_annihilates hVrad
  have hleft (y : Amb n) : P (V x y) = V x y := by
    change proj x (V x y) = V x y
    rw [proj_apply, real_inner_comm (V x y) x, hVtan, zero_smul, smul_zero, sub_zero]
  apply ContinuousLinearMap.ext
  intro y
  change P (fderiv ℝ V x (K x) (P y) + V x (K (P y)) - K (V x (P y))) =
    P (fderiv ℝ V x (P (K x)) (P y))
  rw [hKx, map_sub, map_add]
  have h1 : V x (K (P y)) = 0 := by
    calc
      _ = V x (P (K (P y))) := (DFunLike.congr_fun hright (K (P y))).symm
      _ = _ := by rw [hKhor, map_zero]
  have h2 : P (K (V x (P y))) = 0 := by
    rw [← hleft (P y)]
    exact hKhor (V x (P y))
  rw [h1,h2,map_zero,add_zero,sub_zero]

theorem tensorLieDerivative_of_horizontal_planar {x : Amb n}
    (a b : Amb n) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hKhor : ∀ y, proj x (planeKilling a b (proj x y)) = 0) :
    tensorLieDerivative (planeKilling a b) V x = covDTensor V x (planeKilling a b x) := by
  have hT := hTan x hx
  have he := tensorLieDerivative_proj_of_horizontal V hT.1 hT.2 (planeKilling_tangent a b x) hKhor
  rwa [tangentRoundTensor_proj (tensorLieDerivative_tangent_planar a b hV hTan) hx] at he

end YauGap.Geometry
