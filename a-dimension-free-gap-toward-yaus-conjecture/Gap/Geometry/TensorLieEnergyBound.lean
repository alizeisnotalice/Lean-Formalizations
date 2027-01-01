module

public import Gap.Geometry.TensorLieEnergy

/-! # Uniform control of the stabilizer part of rotation energy -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem hsSq_adjoint (T : End n) : hsSq T.adjoint = hsSq T := by
  rw [hsSq_eq_adjoint_trace,hsSq_eq_adjoint_trace,ContinuousLinearMap.adjoint_adjoint]
  simp only [ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.trace_comp_comm' _ _

theorem hsSq_neg (T : End n) : hsSq (-T) = hsSq T := by
  unfold hsSq
  rw [map_neg,norm_neg]

private theorem hsSq_sub_le (A B : End n) : hsSq (A-B) ≤ 2*(hsSq A+hsSq B) := by
  unfold hsSq
  rw [map_sub]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (tensorCoordinates A) (tensorCoordinates B)) 2
  nlinarith only [h,sq_nonneg (‖tensorCoordinates A‖-‖tensorCoordinates B‖)]

theorem stabilizer_sum_apply_square (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x))
    (u : Amb n) (hu : ⟪u,x⟫_ℝ = 0) :
    (∑ i, ∑ j, ‖planeKilling (b i : Amb n) (b j : Amb n) u‖^2) = (2*(n : ℝ))*‖u‖^2 := by
  let K := fun i j => planeKilling (b i : Amb n) (b j : Amb n)
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) u)
  have he (i j : Fin (n+1)) : ‖K i j u‖^2 = -L (K i j*K i j) := by
    have hA : (K i j).adjoint = -K i j := Rotation.star_planarGenerator _ _
    rw [← real_inner_self_eq_norm_sq]
    have h := ContinuousLinearMap.adjoint_inner_right (A := K i j) u (K i j u)
    change ⟪u,(K i j).adjoint (K i j u)⟫_ℝ = ⟪K i j u,K i j u⟫_ℝ at h
    rw [hA] at h
    change ⟪u,-(K i j (K i j u))⟫_ℝ = _ at h
    rw [inner_neg_right] at h
    exact h.symm
  change ∑ i, ∑ j, ‖K i j u‖^2 = _
  simp_rw [he,Finset.sum_neg_distrib,← map_sum]
  change -L (∑ i, ∑ j, planeKilling (b i : Amb n) (b j : Amb n) *
    planeKilling (b i : Amb n) (b j : Amb n)) = _
  rw [sum_planeKilling_square_round hn hx b,map_smul]
  change -((-2*(n : ℝ))*⟪u,proj x u⟫_ℝ) = _
  have hP : proj x u = u := by
    have hu' : ⟪x,u⟫_ℝ = 0 := (real_inner_comm x u).symm.trans hu
    rw [proj_apply,hu',zero_smul,smul_zero,sub_zero]
  rw [hP,real_inner_self_eq_norm_sq]
  ring

private theorem stabilizer_sum_hsSq_products (hn : 0 < n) {x : Amb n}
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

theorem tensorLieEnergy_le (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hSym : ∀ a b, ⟪a,V x b⟫_ℝ = ⟪b,V x a⟫_ℝ) :
    tensorLieEnergy V x ≤ tensorGradientSq V x + 4*hsSq (V x) := by
  obtain ⟨b,e,hz,he⟩ := exists_round_adapted_basis hn hx
  let r := Real.sqrt (n : ℝ)
  let K := fun i j => planeKilling (e i) (e j)
  let H := fun i j => hsSq (tensorLieDerivative (K i j) V x)
  let D := fun i : Fin (n+1) => hsSq (covDTensor V x (b i : Amb n))
  let T := V x
  have hr : r^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hr' : r ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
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
  let J := fun i j => planeKilling (b i : Amb n) (b j : Amb n)
  have hT : T.adjoint = T := by
    ext1 u
    apply ext_inner_left ℝ
    intro w
    change ⟪w,T.adjoint u⟫_ℝ = ⟪w,T u⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
    exact hSym _ _
  have hStab (i j : Fin (n+1)) : H i.succ j.succ ≤ 4*hsSq (J i j*T) := by
    have hK : K i.succ j.succ = J i j := by
      change planeKilling (e i.succ) (e j.succ) = _
      rw [he,he]
    have hJ : J i j x = 0 := by
      change planeKilling (b i : Amb n) (b j : Amb n) x = 0
      rw [planeKilling_apply,ht,ht,zero_smul,zero_smul,sub_self]
    have hAdj : (J i j).adjoint = -J i j := Rotation.star_planarGenerator _ _
    have hN : hsSq (T*J i j) = hsSq (J i j*T) := by
      rw [← hsSq_adjoint (T*J i j)]
      change hsSq (star (T*J i j)) = _
      have hNeg : (-(J i j))*T = -(J i j*T) := by
        ext1 w
        rfl
      rw [star_mul,show star T = T from hT,show star (J i j) = -J i j from hAdj,
        hNeg,hsSq_neg]
    change hsSq (tensorLieDerivative (K i.succ j.succ) V x) ≤ _
    rw [hK,tensorLieDerivative,hJ,map_zero,zero_add]
    change hsSq (T * J i j-J i j*T) ≤ _
    have h := hsSq_sub_le (T*J i j) (J i j*T)
    rw [hN] at h
    linarith
  have hVsum : (∑ i : Fin (n+1), ∑ j : Fin (n+1), H i.succ j.succ) ≤
      (8*(n : ℝ))*hsSq T := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n+1)))) =>
      Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (n+1)))) => hStab i j))
    simp_rw [← Finset.mul_sum] at h
    change _ ≤ 4*(∑ i, ∑ j, hsSq (J i j*T)) at h
    rw [stabilizer_sum_hsSq_products hn hx b T (hTan x hx).2] at h
    linarith
  have hRows (i : Fin (n+1)) :
      (∑ j : Fin (n+2), H i.succ j) = H i.succ 0 + ∑ j : Fin (n+1), H i.succ j.succ :=
    Fin.sum_univ_succ (f := fun j : Fin (n+2) => H i.succ j)
  have hB : (∑ i, ∑ j, H i j) ≤ (2*(n : ℝ))*((∑ i, D i)+4*hsSq T) := by
    rw [Fin.sum_univ_succ (f := fun i => ∑ j, H i j),Fin.sum_univ_succ (f := H 0),h00,zero_add]
    simp_rw [hRows,h10,h01,Finset.sum_add_distrib,← Finset.mul_sum]
    linarith only [hVsum]
  rw [tensorLieEnergy_eq_basis V x e,tensorGradientSq_eq_frame hn V hx b]
  change (1/(2*(n : ℝ)))*(∑ i, ∑ j, H i j) ≤ (∑ i, D i)+4*hsSq T
  rw [one_div,mul_comm ((2*(n : ℝ))⁻¹),← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
  exact hB

end YauGap.Geometry
