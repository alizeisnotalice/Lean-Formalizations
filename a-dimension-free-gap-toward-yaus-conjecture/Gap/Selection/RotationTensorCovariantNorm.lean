module

public import Gap.Selection.RotationTensorDaviesNorm

@[expose] public noncomputable section

open Filter Set InnerProductSpace MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

/-- The exact horizontal and vertical decomposition for any tangent
two-tensor, including nonsymmetric tensors. -/
theorem tensorLieEnergy_split (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x),
    tensorLieEnergy V x = tensorGradientSq V x +
      (1/(2*(n : ℝ)))*∑ i,∑ j,hsSq (V x * planeKilling (b i : Amb n) (b j : Amb n) -
        planeKilling (b i : Amb n) (b j : Amb n) * V x) := by
  obtain ⟨b,e,hz,he⟩ := exists_round_adapted_basis hn hx
  let r := Real.sqrt (n : ℝ)
  let K := fun i j => planeKilling (e i) (e j)
  let H := fun i j => hsSq (tensorLieDerivative (K i j) V x)
  let D := fun i : Fin (n+1) => hsSq (covDTensor V x (b i : Amb n))
  have hr : r^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hR : r*(n : ℝ)⁻¹ = r⁻¹ := by rw [← hr]; field_simp
  have ht (i : Fin (n+1)) : ⟪(b i : Amb n),x⟫_ℝ = 0 :=
    (real_inner_comm x (b i : Amb n)).trans
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property)
  have h00 : H 0 0 = 0 := by
    have heq : K 0 0 = 0 := by
      ext1 w
      change planeKilling (e 0) (e 0) w = 0
      rw [planeKilling_apply,sub_self]
    change hsSq (tensorLieDerivative (K 0 0) V x) = _
    rw [heq]
    have hZ : tensorLieDerivative (0 : End n) V x = 0 := by
      unfold tensorLieDerivative
      have h0 : (0 : End n) x = 0 := rfl
      rw [h0,map_zero,mul_zero,zero_mul,add_zero,sub_self]
    rw [hZ]
    unfold hsSq
    simp
  have h01 (i : Fin (n+1)) : H 0 i.succ = (n : ℝ)*D i := by
    let u : Amb n := b i
    let a := (n : ℝ)⁻¹ • x
    let J := planeKilling a u
    have hJ : J = (n : ℝ)⁻¹ • planeKilling x u := planeKilling_smul_first _ _ _
    have hJx : J x = u := hJ ▸ (planeKilling_horizontal hn hx (ht i)).1
    have hHor (w : Amb n) : proj x (J (proj x w)) = 0 := by
      rw [hJ]
      exact DFunLike.congr_fun (planeKilling_horizontal hn hx (ht i)).2 w
    have hK : K 0 i.succ = r • J := by
      change planeKilling (e 0) (e i.succ) = r • J
      rw [hz,he,hJ,planeKilling_smul_first,smul_smul,hR]
    change hsSq (tensorLieDerivative (K 0 i.succ) V x) = _
    rw [hK,tensorLieDerivative_smul_generator,hsSq_smul,hr]
    rw [show J = planeKilling a u from rfl,tensorLieDerivative_of_horizontal_planar a u hV hTan hx hHor]
    rw [show planeKilling a u x = u from hJx]
  have h10 (i : Fin (n+1)) : H i.succ 0 = H 0 i.succ := by
    have hK : K i.succ 0 = (-1 : ℝ) • K 0 i.succ := by
      change planeKilling (e i.succ) (e 0) = (-1 : ℝ) • planeKilling (e 0) (e i.succ)
      rw [planeKilling_swap (e i.succ) (e 0),neg_one_smul]
    change hsSq (tensorLieDerivative (K i.succ 0) V x) = _
    rw [hK,tensorLieDerivative_smul_generator,hsSq_smul,show (-1 : ℝ)^2 = 1 by norm_num,one_mul]
  have hRows (i : Fin (n+1)) :
      (∑ j : Fin (n+2), H i.succ j) = H i.succ 0 + ∑ j : Fin (n+1), H i.succ j.succ :=
    Fin.sum_univ_succ (f := fun j : Fin (n+2) => H i.succ j)
  let J := fun i j => planeKilling (b i : Amb n) (b j : Amb n)
  have hVert (i j : Fin (n+1)) : H i.succ j.succ = hsSq (V x * J i j - J i j * V x) := by
    have hK : K i.succ j.succ = J i j := by
      change planeKilling (e i.succ) (e j.succ) = _
      rw [he,he]
    have hJ : J i j x = 0 := by
      change planeKilling (b i : Amb n) (b j : Amb n) x = 0
      rw [planeKilling_apply,ht,ht,zero_smul,zero_smul,sub_self]
    change hsSq (tensorLieDerivative (K i.succ j.succ) V x) = _
    rw [hK,tensorLieDerivative,hJ,map_zero,zero_add]
  refine ⟨b,?_⟩
  rw [tensorLieEnergy_eq_basis V x e,tensorGradientSq_eq_frame hn V hx b]
  change (1/(2*(n : ℝ)))*(∑ i, ∑ j, H i j) = (∑ i,D i) +
    (1/(2*(n : ℝ)))*∑ i,∑ j,hsSq (V x * J i j - J i j * V x)
  rw [Fin.sum_univ_succ (f := fun i : Fin (n+2) => ∑ j, H i j),
    Fin.sum_univ_succ (f := H 0),h00,zero_add]
  simp_rw [hRows,h10,h01,hVert,Finset.sum_add_distrib,← Finset.mul_sum]
  field_simp
  <;> ring

theorem tensorGradientSq_le_lieEnergy (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    tensorGradientSq V x ≤ tensorLieEnergy V x := by
  obtain ⟨b,hb⟩ := tensorLieEnergy_split hn hV hTan hx
  rw [hb]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

end YauGap.Selection
