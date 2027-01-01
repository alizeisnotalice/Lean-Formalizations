module

public import Gap.Geometry.TensorHessianEnergy
public import Gap.Geometry.VectorStabilizer

/-! # Horizontal and stabilizer energies of genuine tensor Lie derivatives -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Submodule
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

/-- Pointwise sum of squared rotation derivatives, with the spherical
diffusion normalization and with both orientations counted. -/
def tensorLieEnergy (V : Amb n → End n) (x : Amb n) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  (1/(2*(n : ℝ))) * ∑ i, ∑ j, hsSq (tensorLieDerivative (planeKilling (e i) (e j)) V x)

/-- Pointwise rotation derivative energy measured in the genuine covariant
gradient. Its horizontal part is the tensor Hessian energy. -/
def tensorLieGradientEnergy (V : Amb n → End n) (x : Amb n) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  (1/(2*(n : ℝ))) * ∑ i, ∑ j, tensorGradientSq (tensorLieDerivative (planeKilling (e i) (e j)) V) x

private def tensorLieEvalLinear (V : Amb n → End n) (x : Amb n) : End n →ₗ[ℝ] End n :=
  { toFun := fun K => tensorLieDerivative K V x
    map_add' := fun K J => tensorLieDerivative_add_generator K J V x
    map_smul' := fun a K => tensorLieDerivative_smul_generator a K V x }

theorem tensorLieEnergy_eq_basis (V : Amb n → End n) (x : Amb n)
    (b : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    tensorLieEnergy V x =
      (1/(2*(n : ℝ))) * ∑ i, ∑ j, hsSq (tensorLieDerivative (planeKilling (b i) (b j)) V x) := by
  let A := tensorCoordinates.comp (tensorLieEvalLinear V x)
  let J : TensorCoordinates n →ₗ[ℝ] TensorCoordinates n →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun U W => ⟪U,W⟫_ℝ)
      (by intro u v w; rw [inner_add_left])
      (by intro a u v; rw [real_inner_smul_left,smul_eq_mul])
      (by intro u v w; rw [inner_add_right])
      (by intro a u v; rw [real_inner_smul_right,smul_eq_mul])
  have he (K : End n) : J (A K) (A K) = hsSq (tensorLieDerivative K V x) := by
    change ⟪A K,A K⟫_ℝ = ‖A K‖^2
    exact real_inner_self_eq_norm_sq _
  have h := plane_generator_bilinear_basis_eq A J (EuclideanSpace.basisFun (Fin (n+2)) ℝ) b
  simp only [he] at h
  exact congrArg (fun r : ℝ => (1/(2*(n : ℝ)))*r) h

private def tensorGradientEvalLinear (x u : Amb n) : smoothTensorFields n →ₗ[ℝ] TensorCoordinates n :=
  { toFun := fun T => tensorCoordinates (covDTensor T x u)
    map_add' := by
      intro V W
      change tensorCoordinates (covDTensor (↑V + ↑W) x u) = _
      rw [covDTensor_add_field ((mem_smoothTensorFields _).1 V.property)
        ((mem_smoothTensorFields _).1 W.property),map_add]
    map_smul' := by
      intro a V
      change tensorCoordinates (covDTensor (a • (↑V : Amb n → End n)) x u) = _
      rw [covDTensor_smul_field,map_smul]
      rfl }

theorem tensorLieGradientEnergy_eq_basis {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n)
    (b : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    tensorLieGradientEnergy V x =
      (1/(2*(n : ℝ))) * ∑ i, ∑ j, tensorGradientSq (tensorLieDerivative (planeKilling (b i) (b j)) V) x := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let v : smoothTensorFields n := ⟨V,(mem_smoothTensorFields _).2 hV⟩
  let E : Module.End ℝ (smoothTensorFields n) →ₗ[ℝ] smoothTensorFields n :=
    { toFun := fun A => A v, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let A := E.comp tensorLieActionLinear
  let D := fun i : Fin (n+2) => tensorGradientEvalLinear x (e i)
  let J₀ := fun i : Fin (n+2) =>
    LinearMap.mk₂ ℝ (fun U W => ⟪D i U,D i W⟫_ℝ)
      (by intro u v w; simp only [map_add,inner_add_left])
      (by intro a u v; simp only [map_smul,real_inner_smul_left,smul_eq_mul])
      (by intro u v w; simp only [map_add,inner_add_right])
      (by intro a u v; simp only [map_smul,real_inner_smul_right,smul_eq_mul])
  let J : smoothTensorFields n →ₗ[ℝ] smoothTensorFields n →ₗ[ℝ] ℝ := ∑ i, J₀ i
  have he (K : End n) : J (A K) (A K) = tensorGradientSq (tensorLieDerivative K V) x := by
    unfold J
    simp only [LinearMap.sum_apply]
    change (∑ i, ⟪D i (A K),D i (A K)⟫_ℝ) = _
    simp only [real_inner_self_eq_norm_sq]
    rfl
  have h := plane_generator_bilinear_basis_eq A J e b
  simp only [he] at h
  exact congrArg (fun r : ℝ => (1/(2*(n : ℝ)))*r) h

theorem tensorGradientSq_smul_field (a : ℝ) (V : Amb n → End n) (x : Amb n) :
    tensorGradientSq (a • V) x = a^2*tensorGradientSq V x := by
  unfold tensorGradientSq
  simp only [covDTensor_smul_field,hsSq_smul,Finset.mul_sum]

theorem tensorHessianSq_le_tensorLieGradientEnergy (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    tensorHessianSq V x ≤ tensorLieGradientEnergy V x := by
  obtain ⟨b,e,hz,he⟩ := exists_round_adapted_basis hn hx
  let r := Real.sqrt (n : ℝ)
  let K := fun i j => planeKilling (e i) (e j)
  let H := fun i j => tensorGradientSq (tensorLieDerivative (K i j) V) x
  let D := fun i : Fin (n+1) => ∑ j : Fin (n+1),
    hsSq (covDTensor (fun y => covDTensor V y (b j : Amb n)) x (b i : Amb n))
  have hr : r^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hr' : r ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hR : r*(n : ℝ)⁻¹ = r⁻¹ := by rw [← hr]; field_simp
  have h01 (i : Fin (n+1)) : H 0 i.succ = (n : ℝ)*D i := by
    let u : Amb n := b i
    let a := (n : ℝ)⁻¹ • x
    let J := planeKilling a u
    have hJ : J = (n : ℝ)⁻¹ • planeKilling x u := planeKilling_smul_first _ _ _
    have hT : ⟪u,x⟫_ℝ = 0 :=
      (real_inner_comm x u).trans (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property)
    have hJx : J x = u := hJ ▸ (planeKilling_horizontal hn hx hT).1
    have hHor (w : Amb n) : proj x (J (proj x w)) = 0 := by
      rw [hJ]
      exact DFunLike.congr_fun (planeKilling_horizontal hn hx hT).2 w
    have hK : K 0 i.succ = r • J := by
      change planeKilling (e 0) (e i.succ) = r • J
      rw [hz,he,hJ,planeKilling_smul_first,smul_smul,hR]
    change tensorGradientSq (tensorLieDerivative (K 0 i.succ) V) x = _
    rw [hK,funext (tensorLieDerivative_smul_generator r J V)]
    change tensorGradientSq (r • tensorLieDerivative J V) x = _
    rw [tensorGradientSq_smul_field,hr,tensorGradientSq_eq_frame hn _ hx b]
    unfold D
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hp : proj x (b j : Amb n) = b j := by
      rw [proj_apply,Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).property,
        zero_smul,smul_zero,sub_zero]
    have hh := covDTensor_lieDerivative_of_horizontal hn a u hV hx hHor hp
    change covDTensor (tensorLieDerivative J V) x (b j : Amb n) =
      covDTensor (fun y => covDTensor V y (b j : Amb n)) x (J x) at hh
    rw [hh,hJx]
  have h10 (i : Fin (n+1)) : H i.succ 0 = H 0 i.succ := by
    have hK : K i.succ 0 = (-1 : ℝ) • K 0 i.succ := by
      change planeKilling (e i.succ) (e 0) = (-1 : ℝ) • planeKilling (e 0) (e i.succ)
      rw [planeKilling_swap (e i.succ) (e 0),neg_one_smul]
    change tensorGradientSq (tensorLieDerivative (K i.succ 0) V) x = _
    rw [hK,funext (tensorLieDerivative_smul_generator (-1) (K 0 i.succ) V)]
    change tensorGradientSq ((-1 : ℝ) • tensorLieDerivative (K 0 i.succ) V) x = _
    rw [tensorGradientSq_smul_field,show (-1 : ℝ)^2 = 1 by norm_num,one_mul]
  have hNonneg (i j : Fin (n+2)) : 0 ≤ H i j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRows (i : Fin (n+1)) :
      (∑ j : Fin (n+2), H i.succ j) = H i.succ 0 + ∑ j : Fin (n+1), H i.succ j.succ :=
    Fin.sum_univ_succ (f := fun j : Fin (n+2) => H i.succ j)
  have hBound : (2*(n : ℝ))*(∑ i, D i) ≤ ∑ i, ∑ j, H i j := by
    rw [Fin.sum_univ_succ (f := fun i => ∑ j, H i j),Fin.sum_univ_succ (f := H 0)]
    simp_rw [hRows,h10,h01,Finset.sum_add_distrib,← Finset.mul_sum]
    have hV : 0 ≤ ∑ i : Fin (n+1), ∑ j : Fin (n+1), H i.succ j.succ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hNonneg i.succ j.succ
    linarith only [hNonneg 0 0,hV]
  rw [tensorHessianSq_eq_tangentFrame hn hV hx b e hz he,tensorLieGradientEnergy_eq_basis hV x e]
  change (∑ i, D i) ≤ (1/(2*(n : ℝ)))*∑ i, ∑ j, H i j
  rw [one_div,mul_comm ((2*(n : ℝ))⁻¹),← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact hBound

end YauGap.Geometry
