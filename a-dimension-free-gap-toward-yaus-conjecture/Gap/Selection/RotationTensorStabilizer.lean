module

public import Gap.Selection.RotationTensorCovariantNorm

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

private theorem tensor_stabilizer_left_sum (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x))
    (T : End n) (hT : ∀ v, ⟪T v,x⟫_ℝ = 0) :
    (∑ i, ∑ j, hsSq (planeKilling (b i : Amb n) (b j : Amb n) * T)) =
      (2*(n : ℝ))*hsSq T := by
  let K := fun i j => planeKilling (b i : Amb n) (b j : Amb n)
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  change ∑ i, ∑ j, hsSq (K i j * T) = _
  simp only [hsSq_eq_sum_columns]
  change ∑ i, ∑ j, ∑ k, ‖K i j (T (e k))‖^2 = (2*(n : ℝ))*∑ k, ‖T (e k)‖^2
  calc
    _ = ∑ i, ∑ k, ∑ j, ‖K i j (T (e k))‖^2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ‖K i j (T (e k))‖^2 := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => stabilizer_sum_apply_square hn hx b (T (e k)) (hT _)

theorem tensorLieEnergy_upper_tangent (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    tensorLieEnergy V x ≤ tensorGradientSq V x+4*hsSq (V x) := by
  obtain ⟨b,hb⟩ := tensorLieEnergy_split hn hV hTan hx
  let J := fun i j => planeKilling (b i : Amb n) (b j : Amb n)
  let T := V x
  have hTadj (w : Amb n) : ⟪T.adjoint w,x⟫_ℝ = 0 := by
    change ⟪(V x).adjoint w,x⟫_ℝ = 0
    rw [ContinuousLinearMap.adjoint_inner_left,(hTan x hx).1,inner_zero_right]
  have hFlip (i j : Fin (n+1)) : hsSq (T*J i j) = hsSq (J i j*T.adjoint) := by
    have hAdj : (J i j).adjoint = -J i j := Rotation.star_planarGenerator _ _
    rw [← hsSq_adjoint (T*J i j)]
    change hsSq (star (T*J i j)) = _
    have hNeg : (-(J i j))*T.adjoint = -(J i j*T.adjoint) := by
      ext1 w
      rfl
    rw [star_mul,show star T = T.adjoint from rfl,show star (J i j) = -J i j from hAdj,hNeg,hsSq_neg]
  have hComp (i j : Fin (n+1)) : hsSq (T*J i j-J i j*T) ≤
      2*(hsSq (J i j*T.adjoint)+hsSq (J i j*T)) := by
    have h := norm_sub_le (Geometry.tensorCoordinates (T*J i j)) (Geometry.tensorCoordinates (J i j*T))
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [← map_sub] at hh
    change hsSq (T*J i j-J i j*T) ≤ (‖Geometry.tensorCoordinates (T*J i j)‖+‖Geometry.tensorCoordinates (J i j*T)‖)^2 at hh
    have he : hsSq (T*J i j-J i j*T) ≤ 2*(hsSq (T*J i j)+hsSq (J i j*T)) := by
      unfold hsSq
      unfold hsSq at hh
      nlinarith only [hh,sq_nonneg (‖Geometry.tensorCoordinates (T*J i j)‖-‖Geometry.tensorCoordinates (J i j*T)‖)]
    exact hFlip i j ▸ he
  have hB : (∑ i, ∑ j, hsSq (T*J i j-J i j*T)) ≤ (8*(n : ℝ))*hsSq T := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n+1)))) (fun i _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n+1)))) (fun j _ => hComp i j))
    simp_rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
    change _ ≤ 2*((∑ i,∑ j,hsSq (J i j*T.adjoint)) + ∑ i,∑ j,hsSq (J i j*T)) at h
    rw [tensor_stabilizer_left_sum hn hx b T.adjoint hTadj,
      tensor_stabilizer_left_sum hn hx b T (hTan x hx).2,hsSq_adjoint] at h
    exact h.trans_eq (by ring)
  rw [hb]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by dsimp only [T]; field_simp; ring)

end YauGap.Selection
