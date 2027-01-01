module

public import Gap.Geometry.RankThreeLie

/-! # Differentiating rotation paths on actual covariant three-tensors -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 450000 in
theorem hasDerivAt_rankThreePair {W : ℝ → RankThree n} {a b c : ℝ → Amb n} {s : ℝ}
    {U : RankThree n} {u v w : Amb n}
    (hW : HasDerivAt W U s) (ha : HasDerivAt a u s) (hb : HasDerivAt b v s)
    (hc : HasDerivAt c w s) :
    HasDerivAt (fun t => rankThreePair (W t) (a t) (b t) (c t))
      (rankThreePair U (a s) (b s) (c s) +
        (rankThreePair (W s) u (b s) (c s) + rankThreePair (W s) (a s) v (c s) +
          rankThreePair (W s) (a s) (b s) w)) s := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let L := fun p : Fin (n+2) × Fin (n+2) × Fin (n+2) =>
    (PiLp.proj 2 (fun _ : Fin (n+2) × Fin (n+2) × Fin (n+2) => ℝ) p :
      RankThree n →L[ℝ] ℝ)
  let A := fun (T : RankThree n) (a b c : Amb n) (i j k : Fin (n+2)) =>
    L (i,j,k) T * ⟪e i,a⟫_ℝ * ⟪e j,b⟫_ℝ * ⟪e k,c⟫_ℝ
  let F := fun (i j k : Fin (n+2)) => A U (a s) (b s) (c s) i j k +
    (A (W s) u (b s) (c s) i j k + A (W s) (a s) v (c s) i j k +
      A (W s) (a s) (b s) w i j k)
  have h (i j k : Fin (n+2)) : HasDerivAt (fun t => A (W t) (a t) (b t) (c t) i j k)
      (F i j k) s := by
    have h₁ := (L (i,j,k)).hasFDerivAt.comp_hasDerivAt s hW
    have h₂ := (innerSL ℝ (e i)).hasFDerivAt.comp_hasDerivAt s ha
    have h₃ := (innerSL ℝ (e j)).hasFDerivAt.comp_hasDerivAt s hb
    have h₄ := (innerSL ℝ (e k)).hasFDerivAt.comp_hasDerivAt s hc
    have hd := ((h₁.mul h₂).mul h₃).mul h₄
    refine hd.congr_deriv ?_
    unfold F A
    simp only [Function.comp_apply,Pi.mul_apply,innerSL_apply_apply]
    ring
  have hS : HasDerivAt (fun t => ∑ i, ∑ j, ∑ k, A (W t) (a t) (b t) (c t) i j k)
      (∑ i, ∑ j, ∑ k, F i j k) s :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => h i j k
  refine hS.congr_deriv ?_
  unfold F rankThreePair
  simp only [Finset.sum_add_distrib]
  rfl

theorem coordinateRotation_rankThree_pair_derivative_zero (a b x u v w : Amb n)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    HasDerivAt (fun t => rankThreePair (rotateRankThree (coordinateRotation a b t) V x) u v w)
      (rankThreePair (rankThreeLieDerivative (planeKilling a b) V x) u v w) 0 := by
  let g := fun t => coordinateRotation a b t
  let e := fun t => (g t : End n)
  let K := planeKilling a b
  have h0 (x : Amb n) : e 0 x = x := by
    change (coordinateRotation a b 0 : End n) x = x
    rw [coordinateRotation_zero]
    rfl
  have hX := coordinateRotation_curve_derivative_zero a b x
  have hV' := ((hV.differentiable (by simp) (e 0 x)).hasFDerivAt).comp_hasDerivAt 0 hX
  have hD := hasDerivAt_rankThreePair hV'
    (coordinateRotation_curve_derivative_zero a b u)
    (coordinateRotation_curve_derivative_zero a b v)
    (coordinateRotation_curve_derivative_zero a b w)
  change HasDerivAt (fun t => rankThreePair (V (e t x)) (e t u) (e t v) (e t w))
    (rankThreePair (fderiv ℝ V (e 0 x) (K x)) (e 0 u) (e 0 v) (e 0 w) +
      (rankThreePair (V (e 0 x)) (K u) (e 0 v) (e 0 w) +
        rankThreePair (V (e 0 x)) (e 0 u) (K v) (e 0 w) +
        rankThreePair (V (e 0 x)) (e 0 u) (e 0 v) (K w))) 0 at hD
  simp only [h0] at hD
  simp_rw [rankThreePair_rotate,rankThreeLieDerivative_pair]
  exact hD

theorem coordinateRotation_rankThree_derivative_zero (a b x : Amb n)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    HasDerivAt (fun t => rotateRankThree (coordinateRotation a b t) V x)
      (rankThreeLieDerivative (planeKilling a b) V x) 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply hasDerivWithinAt_univ.mp
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  apply hasFDerivWithinAt_euclidean.mpr
  rintro ⟨i,j,k⟩
  have h := coordinateRotation_rankThree_pair_derivative_zero a b x (e i) (e j) (e k) hV
  have he (T : RankThree n) : rankThreePair T (e i) (e j) (e k) = T.ofLp (i,j,k) :=
    rankThreePair_e T i j k
  simp_rw [he] at h
  exact h.hasDerivWithinAt.hasFDerivWithinAt

end YauGap.Geometry
