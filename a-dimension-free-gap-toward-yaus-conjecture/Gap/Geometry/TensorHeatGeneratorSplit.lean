module

public import Gap.Geometry.TensorHeatTangent

/-! # The adapted orthonormal-frame split of the tensor rotation generator -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem tensorLieDerivative_smul_generator (a : ℝ) (K : End n)
    (V : Amb n → End n) (x : Amb n) :
    tensorLieDerivative (a • K) V x = a • tensorLieDerivative K V x := by
  apply ContinuousLinearMap.ext
  intro y
  change fderiv ℝ V x (a • K x) y + V x (a • K y) - a • K (V x y) =
    a • (fderiv ℝ V x (K x) y + V x (K y) - K (V x y))
  rw [map_smul, map_smul]
  change a • (fderiv ℝ V x (K x) y) + a • V x (K y) - a • K (V x y) = _
  rw [smul_sub, smul_add]

theorem tensorLieDerivative_smul_field (a : ℝ) (K : End n)
    (V : Amb n → End n) (x : Amb n) :
    tensorLieDerivative K (fun y => a • V y) x = a • tensorLieDerivative K V x := by
  unfold tensorLieDerivative
  have he : (fun y => a • V y) = a • V := rfl
  rw [he, fderiv_const_smul_field]
  apply ContinuousLinearMap.ext
  intro y
  change a • fderiv ℝ V x (K x) y + a • V x (K y) - K (a • V x y) =
    a • (fderiv ℝ V x (K x) y + V x (K y) - K (V x y))
  rw [map_smul,smul_sub,smul_add]

theorem tensorLieDerivative_smul_second (a : ℝ) (K : End n)
    (V : Amb n → End n) (x : Amb n) :
    tensorLieDerivative (a • K) (tensorLieDerivative (a • K) V) x =
      a ^ 2 • tensorLieDerivative K (tensorLieDerivative K V) x := by
  rw [tensorLieDerivative_smul_generator,
    funext (tensorLieDerivative_smul_generator a K V),
    tensorLieDerivative_smul_field, smul_smul, pow_two]

theorem planeKilling_swap (u v : Amb n) : planeKilling u v = -planeKilling v u := by
  apply ContinuousLinearMap.ext
  intro y
  change planeKilling u v y = -planeKilling v u y
  rw [planeKilling_apply, planeKilling_apply, neg_sub]

/-- The rough Laplacian in an orthonormal tangent frame. For each frame
vector the frozen ambient vector is projected before taking a derivative. -/
def roughLapTensorInFrame {x : Amb n}
    (b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x)) (V : Amb n → End n) : End n :=
  ∑ i, covDTensor (fun y => covDTensor V y (b i)) x (b i)

/-- The exact local generator identity after including both horizontal and
stabilizer rotations at a point of the scaled unit-curvature sphere. -/
theorem tensorRotation_generator_adapted (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hSym : ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    (b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x)) :
    let e : Fin (n+2) → Amb n := Fin.cons ((Real.sqrt (n : ℝ))⁻¹ • x) (fun i => b i)
    let K := fun i j => planeKilling (e i) (e j)
    (1 / (2*(n : ℝ))) • (∑ i, ∑ j, tensorLieDerivative (K i j) (tensorLieDerivative (K i j) V) x) =
      roughLapTensorInFrame b V +
        (2/(n : ℝ)) • (LinearMap.trace ℝ (Amb n) (V x).toLinearMap • proj x - ((n : ℝ)+1) • V x) := by
  let r := Real.sqrt (n : ℝ)
  let z := r⁻¹ • x
  let e : Fin (n+2) → Amb n := Fin.cons z (fun i => b i)
  let K := fun i j => planeKilling (e i) (e j)
  let H := fun i j => tensorLieDerivative (K i j) (tensorLieDerivative (K i j) V) x
  let J := fun i : Fin (n+1) => covDTensor (fun y => covDTensor V y (b i)) x (b i)
  let S := LinearMap.trace ℝ (Amb n) (V x).toLinearMap • proj x - ((n : ℝ)+1) • V x
  have hr : r ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hr' : r ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hR : r * (n : ℝ)⁻¹ = r⁻¹ := by
    rw [← hr]
    field_simp
  have h0 : H 0 0 = 0 := by
    have hK : K 0 0 = 0 := by
      ext1 u
      change planeKilling z z u = 0
      rw [planeKilling_apply, sub_self]
    rw [show H 0 0 = tensorLieDerivative (K 0 0) (tensorLieDerivative (K 0 0) V) x from rfl, hK]
    have hz : (0 : End n) x = 0 := rfl
    simp only [tensorLieDerivative,hz,map_zero,zero_mul,mul_zero,sub_self,zero_add]
  have h01 (i : Fin (n+1)) : H 0 i.succ = (n : ℝ) • J i := by
    have hi : ⟪(b i : Amb n),x⟫_ℝ = 0 :=
      (real_inner_comm x (b i : Amb n)).trans
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property)
    let A := (n : ℝ)⁻¹ • planeKilling x (b i : Amb n)
    have hK : K 0 i.succ = r • A := by
      change planeKilling (r⁻¹ • x) (b i : Amb n) = r • A
      rw [planeKilling_smul_first, show A = (n : ℝ)⁻¹ • planeKilling x (b i : Amb n) from rfl,
        smul_smul,hR]
    have hL := tensorLieDerivative_horizontal_second hn hV hTan hx hi
    change tensorLieDerivative A (tensorLieDerivative A V) x = J i at hL
    change tensorLieDerivative (K 0 i.succ) (tensorLieDerivative (K 0 i.succ) V) x = _
    rw [hK,tensorLieDerivative_smul_second,hL,hr]
  have h10 (i : Fin (n+1)) : H i.succ 0 = (n : ℝ) • J i := by
    have hK : K i.succ 0 = (-1 : ℝ) • K 0 i.succ := by
      rw [neg_one_smul]
      exact planeKilling_swap _ _
    change tensorLieDerivative (K i.succ 0) (tensorLieDerivative (K i.succ 0) V) x = _
    rw [hK,tensorLieDerivative_smul_second]
    norm_num only [neg_sq,one_pow,one_smul]
    exact h01 i
  have h11 : (1/2 : ℝ) • (∑ i : Fin (n+1), ∑ j : Fin (n+1), H i.succ j.succ) = (2 : ℝ) • S :=
    stabilizer_double_commutator_round hn hx b hTan hSym
  have hSum : (∑ i, ∑ j, H i j) =
      (n : ℝ) • (∑ i, J i) + (n : ℝ) • (∑ i, J i) +
        ∑ i : Fin (n+1), ∑ j : Fin (n+1), H i.succ j.succ := by
    simp only [Fin.sum_univ_succ (n := n+1), h0, h01,h10, zero_add, Finset.sum_add_distrib, ← Finset.smul_sum]
    abel
  change (1 / (2*(n : ℝ))) • (∑ i, ∑ j, H i j) = (∑ i, J i) + (2/(n : ℝ)) • S
  have hEq : 1 / (2 * (n : ℝ)) = (n : ℝ)⁻¹ * (1 / 2) := by ring
  have hEq' : (1 / (2 * (n : ℝ))) * (n : ℝ) = 1/2 := by field_simp
  have hn' : (n : ℝ)⁻¹ * 2 = 2 / n := by ring
  have hVert : (1 / (2*(n : ℝ))) • (∑ i : Fin (n+1), ∑ j : Fin (n+1), H i.succ j.succ) =
      (2 / (n : ℝ)) • S := by
    rw [hEq, ← smul_smul, h11, smul_smul,hn']
  rw [hSum, smul_add, smul_add, hVert]
  simp only [smul_smul,hEq']
  have hCross : (1/2 : ℝ) • (∑ i, J i) + (1/2 : ℝ) • (∑ i, J i) = ∑ i, J i := by
    rw [← add_smul (1/2 : ℝ) (1/2 : ℝ) (∑ i, J i),
      show (1/2 : ℝ)+(1/2 : ℝ)=1 by norm_num,one_smul]
  rw [hCross]

end YauGap.Geometry
