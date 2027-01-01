module

public import Gap.Recovery.PerturbationSectionMultiplier
public import Gap.Geometry.RankThreeLieGreen
public import Gap.Angular.ZonalRotationGenerator

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Moving InnerProductSpace NormedSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem rankThreeLength_derivative_along_rotation (a b x : Amb n)
    {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y) {ε : ℝ} (hε : 0 < ε) :
    fderiv ℝ (regularizedLength ε Y) x (planeKilling a b x) =
      ⟪rankThreeLieDerivative (planeKilling a b) Y x,Y x⟫_ℝ / regularizedLength ε Y x := by
  let U := regularizedLength ε Y
  let g := fun t => coordinateRotation a b t
  let e := fun t => (g t : End n)
  let P := fun t => rotateRankThree (g t) Y x
  let D := rankThreeLieDerivative (planeKilling a b) Y x
  have hU := regularizedLength_smooth hε hY
  have h0 : e 0 x = x := by change (coordinateRotation a b 0 : End n) x = x; rw [coordinateRotation_zero]; rfl
  have hdU := ((hU.differentiable (by simp) (e 0 x)).hasFDerivAt).comp_hasDerivAt 0
    (coordinateRotation_curve_derivative_zero a b x)
  rw [h0] at hdU
  have hdP : HasDerivAt P D 0 := coordinateRotation_rankThree_derivative_zero a b x hY
  have hp : P 0 = Y x := by simp [P,g,coordinateRotation_zero,rotateRankThree_one]
  have hS : 0 < ⟪P 0,P 0⟫_ℝ+ε := add_pos_of_nonneg_of_pos real_inner_self_nonneg hε
  have hd := ((hdP.inner ℝ hdP).add_const ε).sqrt hS.ne'
  have he : (fun t => Real.sqrt (⟪P t,P t⟫_ℝ+ε)) = fun t => U (e t x) := by
    funext t
    unfold U regularizedLength
    congr 2
    exact rankThreePullback_inner (g t) (Y (e t x)) (Y (e t x))
  change HasDerivAt (fun t => Real.sqrt (⟪P t,P t⟫_ℝ+ε)) _ 0 at hd
  rw [he,hp,real_inner_comm (Y x) D] at hd
  have hUpos : 0 < U x := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos real_inner_self_nonneg hε)
  refine (hdU.unique hd).trans ?_
  change (⟪Y x,D⟫_ℝ+⟪Y x,D⟫_ℝ)/(2*(U x)) = ⟪D,Y x⟫_ℝ/U x
  rw [real_inner_comm (Y x) D]
  field_simp <;> ring

/-- The true rank-three rotation derivative controls the gradient of its
regularized length, without coordinate-count factors. -/
theorem round_rankThree_length_gradSq_le (hn : 0 < n)
    {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y) {ε : ℝ} (hε : 0 < ε)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖gradS (regularizedLength ε Y) x‖^2 ≤ rankThreeLieEnergy Y x := by
  let U := regularizedLength ε Y
  let G := gradS U x
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hU : 0 < U x := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos real_inner_self_nonneg hε)
  have hUL : ‖Y x‖ ≤ U x := by
    apply le_of_sq_le_sq _ hU.le
    rw [show U x^2 = ‖Y x‖^2+ε from regularizedLength_sq hε.le Y x]
    exact le_add_of_nonneg_right hε.le
  have hPoint (i j : Fin (n+2)) : ⟪G,planeKilling (e i) (e j) x⟫_ℝ^2 ≤
      ‖rankThreeLieDerivative (planeKilling (e i) (e j)) Y x‖^2 := by
    let D := rankThreeLieDerivative (planeKilling (e i) (e j)) Y x
    rw [← real_inner_comm G (planeKilling (e i) (e j) x),show G = gradS U x from rfl,inner_gradS_planeKilling,
      rankThreeLength_derivative_along_rotation (e i) (e j) x hY hε]
    change (⟪D,Y x⟫_ℝ/U x)^2 ≤ ‖D‖^2
    rw [← sq_abs,abs_div,abs_of_pos hU]
    apply pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hU.le) _ 2
    apply (div_le_iff₀ hU).2
    exact (abs_real_inner_le_norm D (Y x)).trans (mul_le_mul_of_nonneg_left hUL (norm_nonneg _))
  have hSummed := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (n+2)) _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin (n+2)) _ => hPoint i j))
  have hTan : ⟪G,x⟫_ℝ = 0 := proj_tangent hn hx _
  rw [sum_planeKilling_inner_sq e G x,hTan,hx,Real.sq_sqrt (Nat.cast_nonneg n)] at hSummed
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at hSummed
  have hN : 0 < (2*(n:ℝ)) := by exact mul_pos (by norm_num) (by exact_mod_cast hn)
  have h := (le_div_iff₀ hN).2 (show ‖G‖^2*(2*(n:ℝ)) ≤ _ by convert hSummed using 1 <;> ring)
  unfold rankThreeLieEnergy
  change ‖G‖^2 ≤ (1/(2*(n:ℝ)))*(∑ i,∑ j, ‖rankThreeLieDerivative (planeKilling (e i) (e j)) Y x‖^2)
  exact h.trans_eq (by ring)

end YauGap.Recovery
